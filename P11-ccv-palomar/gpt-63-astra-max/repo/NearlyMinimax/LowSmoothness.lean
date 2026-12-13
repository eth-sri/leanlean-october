module

public import NearlyMinimax.Ternary

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace NearlyMinimax

/-! # Finite low-smoothness experiment

This file constructs the activation prior and finite conditional response
likelihood used in the paper's small-smoothness lower bound. It proves the
prior derivative, the exact zero/one-observation cancellation, and centering
of the observable score. All expectations below are actual finite sums.
-/

/-- The prior `(t/2, 1-t, t/2)` on the latent values `(-1,0,1)`. -/
def activationPriorMass (t : ℝ) : Fin 3 → ℝ := ![t / 2, 1 - t, t / 2]

/-- Its signed derivative, `(1/2,-1,1/2)`. -/
def activationPriorDerivative : Fin 3 → ℝ := ![(1 / 2 : ℝ), -1, 1 / 2]

section
variable {m : ℕ} (t : ℝ) (F : ℝ → (Fin m → Fin 3) → ℝ) (ξ : Fin m → Fin 3)

theorem activation_prior_normalized : ∑ y, activationPriorMass t y = 1 := by
  simp [Fin.sum_univ_succ, activationPriorMass]
  ring

theorem activation_prior_nonnegative (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ y, 0 ≤ activationPriorMass t y := by
  intro y
  fin_cases y <;> simp [activationPriorMass] <;> linarith

theorem activation_prior_hasDerivAt (y : Fin 3) :
    HasDerivAt (fun u => activationPriorMass u y) (activationPriorDerivative y) t := by
  fin_cases y
  · exact (hasDerivAt_id t).div_const 2
  · change HasDerivAt (fun u => 1 - u) (-1) t
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  · exact (hasDerivAt_id t).div_const 2

/-- The independent activation prior on `m` latent coordinates. -/
def activationProductPrior : ℝ :=
  ∏ j, activationPriorMass t (ξ j)

/-- Differentiating the product replaces one factor by its signed derivative. -/
def activationProductPriorDerivative : ℝ :=
  ∑ j, activationPriorDerivative (ξ j) *
    ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k)

theorem activation_product_prior_normalized :
    ∑ ξ, @activationProductPrior m t ξ = 1 := by
  unfold activationProductPrior
  rw [← Fintype.prod_sum]
  simp [activation_prior_normalized]

theorem activation_product_prior_hasDerivAt :
    HasDerivAt (fun u => activationProductPrior u ξ)
      (activationProductPriorDerivative t ξ) t := by
  simpa [activationProductPrior, activationProductPriorDerivative, smul_eq_mul,
    mul_comm] using HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin m)))
        (fun j _ => activation_prior_hasDerivAt t (ξ j))

/-- A finite expectation under the product activation prior. -/
def activationExpectation : ℝ :=
  ∑ ξ, activationProductPrior t ξ * F t ξ

end

section
variable {m : ℕ} {t : ℝ} (j : Fin m) (r : Fin 3 → ℝ) (F : (Fin m → Fin 3) → ℝ)
  (ξ : Fin m → Fin 3)

/-- The coordinate replacement operator `D_j` in the paper. -/
def latentDifference : ℝ :=
  (1 / 2 : ℝ) * F (Function.update ξ j 2) +
    (1 / 2 : ℝ) * F (Function.update ξ j 0) - F (Function.update ξ j 1)

/-- Replacement is integration against the signed derivative of the prior. -/
theorem latent_difference_eq_signed_sum :
    latentDifference j F ξ =
      ∑ z : Fin 3, activationPriorDerivative z * F (Function.update ξ j z) := by
  simp [latentDifference, Fin.sum_univ_succ, activationPriorDerivative]
  ring

private theorem activation_prior_factor (j : Fin m) :
    activationProductPrior t ξ = activationPriorMass t (ξ j) *
      ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k) := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

private theorem activation_coordinate_sum :
    (∑ ξ : Fin m → Fin 3, r (ξ j) *
      (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k)) * F ξ) =
      ∑ u : ({k : Fin m // k ≠ j} → Fin 3),
        (∏ k : {k : Fin m // k ≠ j}, activationPriorMass t (u k)) *
          ∑ z : Fin 3, r z * F ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) := by
  have hrest (z : Fin 3) (u : {k : Fin m // k ≠ j} → Fin 3) :
      (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j,
        activationPriorMass t ((Equiv.funSplitAt j (Fin 3)).symm (z, u) k)) =
        ∏ k : {k : Fin m // k ≠ j}, activationPriorMass t (u k) := by
    rw [Finset.prod_subtype (p := fun k : Fin m => k ≠ j) _ (by simp [eq_comm])]
    apply Finset.prod_congr rfl
    intro k _
    simp [Equiv.funSplitAt_symm_apply, k.property]
  rw [← (Equiv.funSplitAt j (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [hrest]
  simp only [Equiv.funSplitAt_symm_apply, dite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  grind

variable {F}

/-- The full prior derivative is represented by the sum of observable
coordinate replacements. -/
theorem activation_prior_derivative_replacement :
    (∑ ξ : Fin m → Fin 3, activationProductPriorDerivative t ξ * F ξ) =
      ∑ ξ : Fin m → Fin 3, activationProductPrior t ξ * ∑ j, latentDifference j F ξ := by
  unfold activationProductPriorDerivative
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hupdate (z z' : Fin 3) (u : {k : Fin m // k ≠ j} → Fin 3) :
      Function.update ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) j z' =
        (Equiv.funSplitAt j (Fin 3)).symm (z', u) := by
    funext k
    by_cases h : k = j
    · subst k
      simp [Equiv.funSplitAt_symm_apply]
    simp [*]
  have hD (z : Fin 3) (u : {k : Fin m // k ≠ j} → Fin 3) :
      latentDifference j F ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) =
        ∑ z' : Fin 3, activationPriorDerivative z' *
          F ((Equiv.funSplitAt j (Fin 3)).symm (z', u)) := by
    rw [latent_difference_eq_signed_sum]
    simp_rw [hupdate]
  simp_rw [activation_prior_factor _ j]
  rw [activation_coordinate_sum,
    activation_coordinate_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [hD]
  rw [← Finset.sum_mul, activation_prior_normalized]
  simp

end

/-- Symmetric replacement of one real latent coordinate by `+1,-1,0`. -/
def symmetricDifference (H : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * H 1 + (1 / 2 : ℝ) * H (-1) - H 0

/-- Response likelihood of one patch, with all other latent coordinates
absorbed into the regression vector `g`. -/
def patchResponseProduct {n : ℕ} (a V η : ℝ) (g w : Fin n → ℝ)
    (y : Fin n → Fin 3) (z : ℝ) : ℝ :=
  ∏ i, ternaryMass a (g i + η * w i * z) V (y i)

section
variable {m n : ℕ} (a v V : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3)
  (η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ) (ha : a ≠ 0) (i : Fin n)
  (hw : ∀ k, k ≠ i → w k = 0)

/-- Differentiation in the variance of observation `i` only. -/
def patchVarianceTerm : ℝ :=
  ternaryVarianceDerivative a (y i) *
    ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      ternaryMass a (g k + η * w k * z) V (y k)

/-- The numerator of the observable patch score in equation (small-s-score). -/
def patchScoreNumerator : ℝ :=
  symmetricDifference (patchResponseProduct a V η g w y) -
    η ^ 2 * ∑ i, (w i) ^ 2 * patchVarianceTerm a V η g w y z i

/-- The observable patch score itself. -/
def patchObservableScore : ℝ :=
  patchScoreNumerator a V η g w y z / patchResponseProduct a V η g w y z

include ha

/-- Each conditional sample likelihood sums to one. -/
theorem patch_response_normalized :
    ∑ y, patchResponseProduct a V η g w y z = 1 := by
  unfold patchResponseProduct
  rw [← Fintype.prod_sum]
  simp [ternary_normalized ha]

omit ha
include hw

private theorem patch_product_singleton :
    patchResponseProduct a V η g w y z =
      ternaryMass a (g i + η * w i * z) V (y i) *
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k) V (y k) := by
  unfold patchResponseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  grind

omit hw

/-- A patch containing no effective observation has zero score numerator. -/
theorem patch_score_cancel_zero
    (hw : ∀ i, w i = 0) :
    patchScoreNumerator a V η g w y z = 0 := by
  simp [patchScoreNumerator, symmetricDifference, patchResponseProduct, hw]
  ring

include ha hw in
/-- The exact heat cancellation for a patch containing at most one effective
observation. It holds for every current value `z` of the latent coordinate. -/
theorem patch_score_cancel_singleton :
    patchScoreNumerator a V η g w y z = 0 := by
  have hterm : ∑ k, (w k) ^ 2 * patchVarianceTerm a V η g w y z k =
      (w i) ^ 2 * patchVarianceTerm a V η g w y z i := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      simp [hw k hki]
    · simp
  have hvar : patchVarianceTerm a V η g w y z i =
      ternaryVarianceDerivative a (y i) *
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k) V (y k) := by
    unfold patchVarianceTerm
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp [hw k (Finset.ne_of_mem_erase hk)]
  unfold patchScoreNumerator symmetricDifference
  rw [hterm, hvar, patch_product_singleton a V η g w y 1 i hw,
    patch_product_singleton a V η g w y (-1) i hw,
    patch_product_singleton a V η g w y 0 i hw]
  simp only [mul_one, mul_neg_one, mul_zero, add_zero]
  have hheat := ternary_finite_difference a (g i) V η (w i) ha (y i)
  grind

private theorem patch_variance_term_eq_product :
    patchVarianceTerm a V η g w y z i =
      ∏ k : Fin n, if k = i then ternaryVarianceDerivative a (y k)
        else ternaryMass a (g k + η * w k * z) V (y k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  unfold patchVarianceTerm
  congr 1
  apply Finset.prod_congr rfl
  grind

/-- A variance derivative has zero total mass, observation by observation. -/
theorem patch_variance_term_sum_zero :
    ∑ y : Fin n → Fin 3, patchVarianceTerm a V η g w y z i = 0 := by
  simp_rw [patch_variance_term_eq_product]
  rw [← Fintype.prod_sum (fun k (yk : Fin 3) =>
    if k = i then ternaryVarianceDerivative a yk
      else ternaryMass a (g k + η * w k * z) V yk)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Fin.sum_univ_succ, ternaryVarianceDerivative]
  ring

/-- A finite conditional experiment, with regression depending on the latent
activation vector. The design points can be absorbed into `f`. -/
def finiteResponseLikelihood : ℝ :=
  ∏ i, ternaryMass a (f ξ i) V (y i)

/-- The partial variance derivative of its `i`th observation. -/
def finiteResponseVarianceTerm : ℝ :=
  ternaryVarianceDerivative a (y i) *
    ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (f ξ k) V (y k)

/-- The full variance derivative is the sum of the observation derivatives. -/
theorem finite_response_variance_hasDerivAt :
    HasDerivAt (fun W => finiteResponseLikelihood a W f ξ y)
      (∑ i, finiteResponseVarianceTerm a V f ξ y i) V := by
  simpa [finiteResponseLikelihood, finiteResponseVarianceTerm, smul_eq_mul,
    mul_comm] using HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin n)))
        (fun i _ => ternary_hasDerivAt_variance a (f ξ i) V)

/-- The observation expectation along the path `V(t)=v-eta^2*t`. -/
def finiteExperimentExpectation (t : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (T : (Fin n → Fin 3) → ℝ) : ℝ :=
  ∑ ξ, activationProductPrior t ξ *
    ∑ y, finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y * T y

end

section
variable {m n : ℕ} (a v V η : ℝ) (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ) {t : ℝ}
  (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (ha : a ≠ 0) (y : Fin n → Fin 3)

/-- The unnormalized observable derivative for the full finite experiment. -/
def finiteExperimentScoreNumerator : ℝ :=
  (∑ j, latentDifference j (fun ξ' => finiteResponseLikelihood a V f ξ' y) ξ) -
    η ^ 2 * ∑ i, finiteResponseVarianceTerm a V f ξ y i

/-- The score uses only the data likelihood denominator, never a prior denominator. -/
def finiteExperimentScore : ℝ :=
  finiteExperimentScoreNumerator a V η f ξ y /
    finiteResponseLikelihood a V f ξ y

private theorem latent_difference_response_sum (j : Fin m)
    (F : (Fin m → Fin 3) → (Fin n → Fin 3) → ℝ) (T : (Fin n → Fin 3) → ℝ)
    (ξ : Fin m → Fin 3) :
    latentDifference j (fun ξ' => ∑ y, F ξ' y * T y) ξ =
      ∑ y, latentDifference j (fun ξ' => F ξ' y) ξ * T y := by
  simp [latentDifference, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

variable {a}

/-- Exact observable score representation of the derivative of every data
observable in the finite latent/response experiment. -/
theorem finite_experiment_observable_score_hasDerivAt
    {T : (Fin n → Fin 3) → ℝ}
    (hpositive : ∀ ξ y, 0 < finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y) :
    HasDerivAt (fun u => finiteExperimentExpectation a v η u f T)
      (∑ ξ : Fin m → Fin 3, activationProductPrior t ξ *
        ∑ y : Fin n → Fin 3, finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y *
          T y * finiteExperimentScore a (v - η ^ 2 * t) η f ξ y) t := by
  let V := v - η ^ 2 * t
  let L :=
    finiteResponseLikelihood a V f
  let U :=
    fun ξ y => ∑ i, finiteResponseVarianceTerm a V f ξ y i
  have hV : HasDerivAt (fun u : ℝ => v - η ^ 2 * u) (-η ^ 2) t :=
    ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2))).congr_deriv (by ring)
  have hF : ∀ ξ : Fin m → Fin 3,
      HasDerivAt (fun u => ∑ y : Fin n → Fin 3,
        finiteResponseLikelihood a (v - η ^ 2 * u) f ξ y * T y)
        (-η ^ 2 * ∑ y : Fin n → Fin 3, U ξ y * T y) t := by
    intro ξ
    have hy : ∀ y : Fin n → Fin 3,
        HasDerivAt (fun u => finiteResponseLikelihood a (v - η ^ 2 * u) f ξ y * T y)
          ((-η ^ 2 * U ξ y) * T y) t := by
      intro y
      have hcomp : HasDerivAt
          (fun u => finiteResponseLikelihood a (v - η ^ 2 * u) f ξ y)
          (-η ^ 2 * U ξ y) t :=
        (by
          have hcomp0 := (finite_response_variance_hasDerivAt a
            (v - η ^ 2 * t) f ξ y).comp t hV
          exact hcomp0.congr_deriv (by dsimp [U, V]; ring))
      exact hcomp.mul_const (T y)
    convert HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Fin 3)))
      (fun y _ => hy y) using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  let F := (fun u ξ => ∑ y : Fin n → Fin 3, finiteResponseLikelihood a (v - η ^ 2 * u) f ξ y * T y)
  have h :
      HasDerivAt (fun u => activationExpectation u F)
        (∑ ξ : (Fin m → Fin 3), (activationProductPriorDerivative t ξ * F t ξ +
          activationProductPrior t ξ * (fun ξ => -η ^ 2 * ∑ y : Fin n → Fin 3, U ξ y * T y) ξ)) t :=
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m → Fin 3)))
    (fun ξ _ =>
    (activation_product_prior_hasDerivAt t ξ).mul (hF ξ))
  change HasDerivAt _ _ t at h
  apply h.congr_deriv
  have hscore : ∀ ξ y,
      L ξ y * T y * finiteExperimentScore a V η f ξ y =
        ((∑ j, latentDifference j (fun ξ' => L ξ' y) ξ) - η ^ 2 * U ξ y) * T y := by
    intro ξ y
    dsimp [L, U, finiteExperimentScore, finiteExperimentScoreNumerator]
    have hL : finiteResponseLikelihood a V f ξ y ≠ 0 := ne_of_gt (hpositive ξ y)
    field_simp [hL]
  change (∑ ξ : Fin m → Fin 3,
      (activationProductPriorDerivative t ξ * (∑ y, L ξ y * T y) +
        activationProductPrior t ξ * (-η ^ 2 * ∑ y, U ξ y * T y))) =
      ∑ ξ : Fin m → Fin 3, activationProductPrior t ξ *
        ∑ y : Fin n → Fin 3, L ξ y * T y * finiteExperimentScore a V η f ξ y
  rw [Finset.sum_add_distrib, activation_prior_derivative_replacement]
  have hDsum (ξ : Fin m → Fin 3) :
      (∑ j, latentDifference j (fun ξ' => ∑ y, L ξ' y * T y) ξ) =
        ∑ y, (∑ j, latentDifference j (fun ξ' => L ξ' y) ξ) * T y := by
    simp_rw [latent_difference_response_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
  simp_rw [hDsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [hscore]
  rw [← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  grind

include ha in
/-- Every conditional response distribution of the full experiment normalizes. -/
theorem finite_response_normalized :
    ∑ y, finiteResponseLikelihood a V f ξ y = 1 := by
  unfold finiteResponseLikelihood
  rw [← Fintype.prod_sum]
  simp [ternary_normalized ha]

/-- The conditional response derivative in any observation has zero total mass. -/
theorem finite_response_variance_term_sum_zero
    (i : Fin n) :
    ∑ y, finiteResponseVarianceTerm a V f ξ y i = 0 := by
  simpa [patchVarianceTerm, finiteResponseVarianceTerm] using
    patch_variance_term_sum_zero a V 0 (f ξ) (fun _ => 0) 0 i

include ha

/-- Actual conditional centering of the experiment's score. -/
theorem finite_experiment_score_centered
    (hpositive : ∀ y, 0 < finiteResponseLikelihood a V f ξ y) :
    ∑ y : Fin n → Fin 3,
      finiteResponseLikelihood a V f ξ y * finiteExperimentScore a V η f ξ y = 0 := by
  have heq (y : Fin n → Fin 3) :
      finiteResponseLikelihood a V f ξ y * finiteExperimentScore a V η f ξ y =
        finiteExperimentScoreNumerator a V η f ξ y := by
    unfold finiteExperimentScore
    grind
  simp_rw [heq]
  have hD (j : Fin m) :
      ∑ y : Fin n → Fin 3,
        latentDifference j (fun ξ' => finiteResponseLikelihood a V f ξ' y) ξ = 0 := by
    unfold latentDifference
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp [finite_response_normalized V f _ ha]
    ring
  unfold finiteExperimentScoreNumerator
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  conv_lhs => rhs; arg 2; rw [Finset.sum_comm]
  simp [hD, finite_response_variance_term_sum_zero]

/-- The finite-design version of the random regression field. -/
def latentRegression
    (i : Fin n) : ℝ :=
  base i + η * ∑ j, w i j * ternaryValue 1 (ξ j)

end

section
variable {m n : ℕ} (a V t η : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ) (base : Fin n → ℝ)
  (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3) (j : Fin m) (ha : a ≠ 0) (y : Fin n → Fin 3)
  (hw : ∀ i, ∑ j, (w i j) ^ 2 = 1) (i : Fin n)

/-- Regression with coordinate `j` excluded from the field. -/
def latentRegressionWithout : ℝ :=
  base i + η * ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j, w i k * ternaryValue 1 (ξ k)

/-- Replacing a latent coordinate changes the field only through its own window. -/
theorem latent_regression_update
    (z : Fin 3) :
    latentRegression η base w (Function.update ξ j z) i =
      latentRegressionWithout η base w ξ j i + η * w i j * ternaryValue 1 z := by
  unfold latentRegression latentRegressionWithout
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have heq : (∑ k ∈ (Finset.univ : Finset (Fin m)).erase j,
      w i k * ternaryValue 1 (Function.update ξ j z k)) =
      ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j, w i k * ternaryValue 1 (ξ k) := by
    apply Finset.sum_congr rfl
    grind
  rw [heq]
  ring

/-- The current field has the same excluded-coordinate decomposition. -/
theorem latent_regression_decomposition :
    latentRegression η base w ξ i =
      latentRegressionWithout η base w ξ j i + η * w i j * ternaryValue 1 (ξ j) := by
  simpa using latent_regression_update η base w ξ j i (ξ j)

/-- The actual coordinate likelihood replacement equals the one-dimensional
patch finite difference used in the cancellation proof. -/
theorem latent_regression_likelihood_difference :
    latentDifference j
      (fun ξ' => finiteResponseLikelihood a V (latentRegression η base w) ξ' y) ξ =
      symmetricDifference (patchResponseProduct a V η
        (latentRegressionWithout η base w ξ j) (fun i => w i j) y) := by
  simp [latentDifference, finiteResponseLikelihood, symmetricDifference,
    patchResponseProduct, latent_regression_update, ternaryValue]

/-- The observation variance terms also agree under this patch representation. -/
theorem latent_regression_variance_term :
    finiteResponseVarianceTerm a V (latentRegression η base w) ξ y i =
      patchVarianceTerm a V η (latentRegressionWithout η base w ξ j)
        (fun k => w k j) y (ternaryValue 1 (ξ j)) i := by
  simp [finiteResponseVarianceTerm, patchVarianceTerm, latent_regression_decomposition η base w ξ j]

/-- One coordinate's unnormalized observable score in the full finite experiment. -/
def finiteCoordinateScoreNumerator
    (j : Fin m) : ℝ :=
  latentDifference j (fun ξ' => finiteResponseLikelihood a V f ξ' y) ξ -
    η ^ 2 * ∑ i, (w i j) ^ 2 * finiteResponseVarianceTerm a V f ξ y i

/-- One coordinate's observable score, as in equation (small-s-score). -/
def finiteCoordinateScore
    (j : Fin m) : ℝ :=
  finiteCoordinateScoreNumerator a V η f w ξ y j / finiteResponseLikelihood a V f ξ y

include hw

variable {f}

/-- The observable full score equals the sum of its coordinate scores. -/
theorem finite_experiment_score_decomposition :
    finiteExperimentScore a V η f ξ y =
      ∑ j, finiteCoordinateScore a V η f w ξ y j := by
  unfold finiteExperimentScore finiteCoordinateScore
  have finite_experiment_score_numerator_decomposition :
      finiteExperimentScoreNumerator a V η f ξ y =
        ∑ j, finiteCoordinateScoreNumerator a V η f w ξ y j := by
    unfold finiteExperimentScoreNumerator finiteCoordinateScoreNumerator
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, hw]
    simp
  rw [finite_experiment_score_numerator_decomposition,
    Finset.sum_div]

omit hw
include ha

theorem finite_coordinate_score_centered
    (hpositive : ∀ y, 0 < finiteResponseLikelihood a V f ξ y) :
    ∑ y : Fin n → Fin 3,
      finiteResponseLikelihood a V f ξ y * finiteCoordinateScore a V η f w ξ y j = 0 := by
  have heq (y : Fin n → Fin 3) :
      finiteResponseLikelihood a V f ξ y * finiteCoordinateScore a V η f w ξ y j =
        finiteCoordinateScoreNumerator a V η f w ξ y j := by
    unfold finiteCoordinateScore
    grind
  simp_rw [heq]
  unfold finiteCoordinateScoreNumerator latentDifference
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, finite_response_variance_term_sum_zero]
  simp [finite_response_normalized V f _ ha]
  ring

omit ha

end

section
/-! Differentiation of the actual finite latent experiment after integration
over a finite design measure. Uniform domination is proved from finite polynomial
formulas on a compact box; no bound on the score is assumed. -/

open Metric

section
variable (m n : ℕ) (a v η t : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ)
  (T : (Fin n → Fin 3) → ℝ)

abbrev FiniteExperimentData :=
  ℝ × (((Fin m → Fin 3) → Fin n → ℝ) × ((Fin n → Fin 3) → ℝ))

variable {m n}

def finiteExperimentRawDerivative : ℝ :=
  ∑ ξ, (activationProductPriorDerivative t ξ *
      (∑ y, finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y * T y) +
    activationProductPrior t ξ *
      (∑ y, ((∑ i, finiteResponseVarianceTerm a (v - η ^ 2 * t) f ξ y i) *
        (-η ^ 2)) * T y))

theorem finite_experiment_raw_hasDerivAt :
    HasDerivAt (fun u => finiteExperimentExpectation a v η u f T)
      (finiteExperimentRawDerivative a v η t f T) t := by
  have hV : HasDerivAt (fun u : ℝ => v - η ^ 2 * u) (-η ^ 2) t :=
    ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2))).congr_deriv (by ring)
  unfold finiteExperimentExpectation finiteExperimentRawDerivative
  apply HasDerivAt.fun_sum
  intro ξ _
  apply (activation_product_prior_hasDerivAt t ξ).mul
  apply HasDerivAt.fun_sum
  intro y _
  exact ((finite_response_variance_hasDerivAt a (v - η ^ 2 * t) f ξ y).comp t hV).mul_const (T y)

theorem ternaryMass_joint_continuous (y : Fin 3) :
    Continuous (fun z : ℝ × ℝ => ternaryMass a z.1 z.2 y) := by
  fin_cases y <;> simp [ternaryMass] <;> fun_prop

end

section
variable (m n : ℕ) (a v η : ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3)

private theorem finite_response_data_continuous :
    Continuous (fun z : FiniteExperimentData m n =>
      finiteResponseLikelihood a (v - η ^ 2 * z.1) z.2.1 ξ y) := by
  unfold finiteResponseLikelihood
  apply continuous_finset_prod
  intro i _
  exact (ternaryMass_joint_continuous a (y i)).comp
    ((show Continuous (fun z : FiniteExperimentData m n => z.2.1 ξ i) from by fun_prop).prodMk
      (show Continuous (fun z : FiniteExperimentData m n => v - η ^ 2 * z.1) from by fun_prop))

theorem finite_experiment_expectation_data_continuous :
    Continuous (fun z : FiniteExperimentData m n =>
      finiteExperimentExpectation a v η z.1 z.2.1 z.2.2) := by
  unfold finiteExperimentExpectation
  apply continuous_finset_sum
  intro ξ _
  apply Continuous.mul
  · exact (continuous_iff_continuousAt.mpr (fun t =>
      (activation_product_prior_hasDerivAt t ξ).continuousAt)).comp continuous_fst
  · apply continuous_finset_sum
    intro y _
    exact (finite_response_data_continuous m n a v η ξ y).mul
      ((continuous_apply y).comp (continuous_snd.comp continuous_snd))

theorem finite_experiment_raw_derivative_data_continuous :
    Continuous (fun z : FiniteExperimentData m n =>
      finiteExperimentRawDerivative a v η z.1 z.2.1 z.2.2) := by
  unfold finiteExperimentRawDerivative
  apply continuous_finset_sum
  intro ξ _
  apply Continuous.add
  · apply Continuous.mul
    · unfold activationProductPriorDerivative
      apply continuous_finset_sum
      intro j _
      apply Continuous.const_mul
      apply continuous_finset_prod
      intro k _
      exact (continuous_iff_continuousAt.mpr (fun t =>
        (activation_prior_hasDerivAt t (ξ k)).continuousAt)).comp continuous_fst
    · apply continuous_finset_sum
      intro y _
      exact (finite_response_data_continuous m n a v η ξ y).mul
        ((continuous_apply y).comp (continuous_snd.comp continuous_snd))
  · apply Continuous.mul
    · exact (continuous_iff_continuousAt.mpr (fun t =>
        (activation_product_prior_hasDerivAt t ξ).continuousAt)).comp continuous_fst
    · apply continuous_finset_sum
      intro y _
      apply Continuous.mul
      · apply Continuous.mul_const
        apply continuous_finset_sum
        intro i _
        unfold finiteResponseVarianceTerm
        apply Continuous.const_mul
        apply continuous_finset_prod
        intro k _
        exact (ternaryMass_joint_continuous a (y k)).comp
          ((show Continuous (fun z : FiniteExperimentData m n => z.2.1 ξ k) from by fun_prop).prodMk
            (show Continuous (fun z : FiniteExperimentData m n => v - η ^ 2 * z.1) from by fun_prop))
      fun_prop

/-- Both the expectation and its raw derivative are bounded on each finite
parameter box, including parameter values outside the probability interval. -/
theorem finite_experiment_uniform_box_bound (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ℝ)
      (f : (Fin m → Fin 3) → Fin n → ℝ) (T : (Fin n → Fin 3) → ℝ),
      |t| ≤ R → ‖f‖ ≤ R → ‖T‖ ≤ R →
      ‖finiteExperimentExpectation a v η t f T‖ ≤ B ∧
      ‖finiteExperimentRawDerivative a v η t f T‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : FiniteExperimentData m n) R).exists_bound_of_continuousOn
    ((finite_experiment_expectation_data_continuous m n a v η).prodMk
      (finite_experiment_raw_derivative_data_continuous m n a v η)).continuousOn
  refine ⟨max 1 C, (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _), ?_⟩
  intro t f T ht hf hT
  have hz : (t, (f, T)) ∈ closedBall (0 : FiniteExperimentData m n) R := by
    simp [*]
  exact norm_prod_le_iff.mp ((hC _ hz).trans (le_max_right _ _))

end

section Integrated
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

variable {m n : ℕ} {a v η t : ℝ}

theorem finite_experiment_raw_derivative_eq_score
    {f : (Fin m → Fin 3) → Fin n → ℝ} {T : (Fin n → Fin 3) → ℝ}
    (hpositive : ∀ ξ y, 0 < finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y) :
    finiteExperimentRawDerivative a v η t f T =
      ∑ ξ, activationProductPrior t ξ * ∑ y,
        finiteResponseLikelihood a (v - η ^ 2 * t) f ξ y *
          T y * finiteExperimentScore a (v - η ^ 2 * t) η f ξ y :=
  (finite_experiment_raw_hasDerivAt a v η t f T).unique
    (finite_experiment_observable_score_hasDerivAt v η f hpositive)

/-- The integrated derivative is continuous, so its interval integrability
on a bounded parameter path is a consequence of the actual finite formulas. -/
theorem finite_experiment_integrated_raw_derivative_continuous {ρ M : ℝ}
    {f : α → (Fin m → Fin 3) → Fin n → ℝ} {T : α → (Fin n → Fin 3) → ℝ}
    (hf : Measurable f) (hT : Measurable T)
    (hfBound : ∀ᵐ x ∂μ, ‖f x‖ ≤ ρ) (hTBound : ∀ᵐ x ∂μ, ‖T x‖ ≤ M) :
    Continuous (fun t => ∫ x, finiteExperimentRawDerivative a v η t (f x) (T x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := max (|t| + 1) (max ρ M)
  obtain ⟨B, hB, hBox⟩ := finite_experiment_uniform_box_bound m n a v η R
  let D := fun u x => finiteExperimentRawDerivative a v η u (f x) (T x)
  have hData (u : ℝ) : Measurable (fun x : α => (u, (f x, T x))) :=
    measurable_const.prodMk (hf.prodMk hT)
  have hDData :=
    (finite_experiment_raw_derivative_data_continuous m n a v η).measurable
  have hDmeas (u : ℝ) : Measurable (D u) := by
    fun_prop
  have hCont : ∀ᵐ x ∂μ, ContinuousAt (fun u => D u x) t := by
    apply Filter.Eventually.of_forall
    intro x
    have hDataCont : Continuous (fun u : ℝ => (u, (f x, T x))) :=
      continuous_id.prodMk continuous_const
    have hComp := (finite_experiment_raw_derivative_data_continuous m n a v η).comp hDataCont
    fun_prop
  refine continuousAt_of_dominated (F := D) (bound := fun _ => B)
    (Filter.Eventually.of_forall (fun u => (hDmeas u).aestronglyMeasurable)) ?_ (integrable_const B) hCont
  filter_upwards [ball_mem_nhds t (by norm_num : (0 : ℝ) < 1)] with u hu
  filter_upwards [hfBound, hTBound] with x hfx hTx
  have hut : ‖u - t‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hu
  have huR : |u| ≤ R := by
    have huNorm : ‖u‖ ≤ |t| + 1 := calc
      ‖u‖ ≤ ‖u - t‖ + ‖t‖ := norm_le_norm_sub_add u t
      _ ≤ 1 + ‖t‖ := add_le_add hut.le le_rfl
      _ = |t| + 1 := by rw [Real.norm_eq_abs]; ring
    have huAbs : |u| ≤ |t| + 1 := by simpa only [Real.norm_eq_abs] using huNorm
    exact huAbs.trans (le_max_left _ _)
  grind

/-- Exact score representation after integrating over the design. Likelihood
positivity is needed only at the differentiation point. -/
theorem finite_experiment_integrated_score_hasDerivAt {ρ M : ℝ}
    {f : α → (Fin m → Fin 3) → Fin n → ℝ} {T : α → (Fin n → Fin 3) → ℝ}
    (hf : Measurable f) (hT : Measurable T)
    (hfBound : ∀ᵐ x ∂μ, ‖f x‖ ≤ ρ) (hTBound : ∀ᵐ x ∂μ, ‖T x‖ ≤ M)
    (hpositive : ∀ᵐ x ∂μ, ∀ ξ y,
      0 < finiteResponseLikelihood a (v - η ^ 2 * t) (f x) ξ y) :
    let S := fun x => ∑ ξ, activationProductPrior t ξ * ∑ y,
      finiteResponseLikelihood a (v - η ^ 2 * t) (f x) ξ y *
        T x y * finiteExperimentScore a (v - η ^ 2 * t) η (f x) ξ y
    Integrable S μ ∧ HasDerivAt
      (fun u => ∫ x, finiteExperimentExpectation a v η u (f x) (T x) ∂μ)
      (∫ x, S x ∂μ) t := by
  dsimp only
  obtain ⟨hInt, hDeriv⟩ :
      Integrable (fun x => finiteExperimentRawDerivative a v η t (f x) (T x)) μ ∧
        HasDerivAt (fun u => ∫ x, finiteExperimentExpectation a v η u (f x) (T x) ∂μ)
          (∫ x, finiteExperimentRawDerivative a v η t (f x) (T x) ∂μ) t := by
    let R := max (|t| + 1) (max ρ M)
    obtain ⟨B, hB, hBox⟩ := finite_experiment_uniform_box_bound m n a v η R
    let F := fun u x => finiteExperimentExpectation a v η u (f x) (T x)
    let D := fun u x => finiteExperimentRawDerivative a v η u (f x) (T x)
    have hData (u : ℝ) : Measurable (fun x : α => (u, (f x, T x))) :=
      measurable_const.prodMk (hf.prodMk hT)
    have hFData :=
      (finite_experiment_expectation_data_continuous m n a v η).measurable
    have hDData :=
      (finite_experiment_raw_derivative_data_continuous m n a v η).measurable
    have hFmeas (u : ℝ) : Measurable (F u) := by
      fun_prop
    have hDmeas (u : ℝ) : Measurable (D u) := by
      fun_prop
    have hFields : ∀ᵐ x ∂μ, ‖f x‖ ≤ R ∧ ‖T x‖ ≤ R := by
      filter_upwards [hfBound, hTBound] with x hfx hTx
      grind
    have htR : |t| ≤ R := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (le_max_left _ _)
    have hFint := Integrable.of_bound (hFmeas t).aestronglyMeasurable B (by
      filter_upwards [hFields] with x hx
      grind)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := D) (bound := fun _ => B) (s := ball t 1)
      (ball_mem_nhds t (by norm_num))
      (Filter.Eventually.of_forall (fun u => (hFmeas u).aestronglyMeasurable)) hFint
      (hDmeas t).aestronglyMeasurable ?_ (integrable_const B)
      (Filter.Eventually.of_forall (fun x u _ => finite_experiment_raw_hasDerivAt a v η u (f x) (T x)))
    filter_upwards [hFields] with x hx
    intro u hu
    have hut : ‖u - t‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hu
    have huR : |u| ≤ R := by
      have huNorm : ‖u‖ ≤ |t| + 1 := calc
        ‖u‖ ≤ ‖u - t‖ + ‖t‖ := norm_le_norm_sub_add u t
        _ ≤ 1 + ‖t‖ := add_le_add hut.le le_rfl
        _ = |t| + 1 := by rw [Real.norm_eq_abs]; ring
      have huAbs : |u| ≤ |t| + 1 := by simpa only [Real.norm_eq_abs] using huNorm
      exact huAbs.trans (le_max_left _ _)
    grind
  have he : (fun x => finiteExperimentRawDerivative a v η t (f x) (T x)) =ᵐ[μ]
      (fun x => ∑ ξ, activationProductPrior t ξ * ∑ y,
        finiteResponseLikelihood a (v - η ^ 2 * t) (f x) ξ y *
          T x y * finiteExperimentScore a (v - η ^ 2 * t) η (f x) ξ y) := by
    filter_upwards [hpositive] with x hx
    exact finite_experiment_raw_derivative_eq_score hx
  exact ⟨hInt.congr he, (integral_congr_ae he) ▸ hDeriv⟩

end Integrated
end

/-! # Product Taylor estimates and small-count energy

Analytic and counting estimates for the low-smoothness score. Bounds on
individual response probabilities and their derivatives are propagated
through the actual product likelihood; no score-energy bound is assumed.
-/

section
variable {H D E : ℝ → ℝ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (q d e : ι → ℝ → ℝ)
  (z : ℝ) {B1 B2 : ℝ} (hB1 : 0 ≤ B1) (B : ℝ) (hq : ∀ i ∈ s, HasDerivAt (q i) (d i z) z)

/-- First derivative of a finite product, in the product-rule representation. -/
def finiteProductFirst : ℝ :=
  ∑ i ∈ s, (∏ j ∈ s.erase i, q j z) * d i z

/-- Second derivative obtained by differentiating that product rule. -/
def finiteProductSecond : ℝ :=
  ∑ i ∈ s, ((∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) * d i z +
    (∏ j ∈ s.erase i, q j z) * e i z)

include hq

/-- This is the actual first derivative, rather than just a formal expression. -/
theorem finite_product_hasDerivAt :
    HasDerivAt (fun u => ∏ i ∈ s, q i u) (finiteProductFirst s q d z) z := by
  simpa [finiteProductFirst, smul_eq_mul] using HasDerivAt.fun_finset_prod hq

/-- This is the actual derivative of the first product derivative. -/
theorem finite_product_first_hasDerivAt
    (hd : ∀ i ∈ s, HasDerivAt (d i) (e i z) z) :
    HasDerivAt (finiteProductFirst s q d) (finiteProductSecond s q d e z) z := by
  unfold finiteProductFirst finiteProductSecond
  apply HasDerivAt.fun_sum
  intro i hi
  have hrest : HasDerivAt (fun u => ∏ j ∈ s.erase i, q j u)
      (∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) z := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finset_prod
      (fun j hj => hq j (Finset.mem_of_mem_erase hj))
  exact hrest.mul (hd i hi)

omit hq

private theorem abs_finite_product_le_one {ι : Type*} {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ s, |q i| ≤ 1) : |∏ i ∈ s, q i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg (q i)) hq

include hB1 in
/-- A second product derivative has at most a quadratic factor-count cost. -/
theorem finite_product_second_abs_bound
    (_hB2 : 0 ≤ B2)
    (hq : ∀ i ∈ s, |q i z| ≤ 1) (hd : ∀ i ∈ s, |d i z| ≤ B1)
    (he : ∀ i ∈ s, |e i z| ≤ B2) :
    |finiteProductSecond s q d e z| ≤ s.card * (s.card * B1 ^ 2 + B2) := by
  unfold finiteProductSecond
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i ∈ s, ((s.card : ℝ) * B1 ^ 2 + B2) := by
      apply Finset.sum_le_sum
      intro i hi
      let s' := s.erase i
      have hfirst : |finiteProductFirst s' q d z| ≤ s'.card * B1 := by
        unfold finiteProductFirst
        calc
          _ ≤ ∑ i ∈ s', |(∏ j ∈ s'.erase i, q j z) * d i z| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ s', B1 := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_mul]
            have hp : |∏ j ∈ s'.erase i, q j z| ≤ 1 :=
              abs_finite_product_le_one (fun j hj => (fun j hj => hq j (Finset.mem_of_mem_erase hj)) j
                (Finset.mem_of_mem_erase hj))
            calc
              _ ≤ 1 * B1 := mul_le_mul hp ((fun j hj => hd j (Finset.mem_of_mem_erase hj)) i hi)
                (abs_nonneg _)
                (by norm_num)
              _ = B1 := one_mul B1
          _ = _ := by simp
      have hcard : ((s.erase i).card : ℝ) ≤ s.card := by
        simp [*]
      have hfirst' :=
        hfirst.trans (mul_le_mul_of_nonneg_right hcard hB1)
      have hp : |∏ j ∈ s.erase i, q j z| ≤ 1 :=
        abs_finite_product_le_one (fun j hj => hq j (Finset.mem_of_mem_erase hj))
      calc
        _ ≤ |(∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) * d i z| +
            |(∏ j ∈ s.erase i, q j z) * e i z| := abs_add_le _ _
        _ ≤ (s.card * B1) * B1 + 1 * B2 := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul hfirst' (hd i hi) (abs_nonneg _) (by positivity))
            (mul_le_mul hp (he i hi) (abs_nonneg _) (by norm_num))
        _ = _ := by ring
    _ = _ := by simp; ring

/-- A symmetric second difference is controlled by the second derivative
on `[-1,1]`. This is a mean-value proof of the Taylor remainder estimate. -/
theorem symmetric_difference_abs_bound (hB : 0 ≤ B)
    (hH : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt H (D z) z)
    (hD : ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt D (E z) z)
    (hE : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |E z| ≤ B) :
    |symmetricDifference H| ≤ B := by
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hDdiff (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |D z - D 0| ≤ B := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hD x hx).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hE x hx)
      (convex_Icc (-1 : ℝ) 1) hzero hz
    simp only [Real.norm_eq_abs, sub_zero] at h
    have hzabs := abs_le.mpr hz
    nlinarith
  let G := fun z => H z - H 0 - z * D 0
  have hG (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
      HasDerivAt G (D z - D 0) z := (((hH z hz).sub_const (H 0)).sub
      ((hasDerivAt_id z).mul_const (D 0))).congr_deriv (by ring)
  have hGbound (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |G z| ≤ B * |z| := by
    simpa [G, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hG x hx).hasDerivWithinAt)
        (fun x hx => by bound)
        (convex_Icc (-1 : ℝ) 1) hzero hz
  have hp : |H 1 - H 0 - D 0| ≤ B := by
    simpa [G] using hGbound 1 (by norm_num)
  have hm : |H (-1) - H 0 + D 0| ≤ B := by
    simpa [G] using hGbound (-1) (by norm_num)
  have heq : symmetricDifference H =
      (1 / 2 : ℝ) * (H 1 - H 0 - D 0) + (1 / 2 : ℝ) * (H (-1) - H 0 + D 0) := by
    unfold symmetricDifference
    ring
  rw [heq]
  apply le_trans (abs_add_le _ _)
  calc
    _ ≤ (1 / 2 : ℝ) * B + (1 / 2 : ℝ) * B := by
      rw [abs_mul, abs_mul]
      linarith
    _ = B := by ring

include hB1

/-- A finite product's symmetric difference inherits its derivative bounds. -/
theorem finite_product_symmetric_difference_bound
    (hB2 : 0 ≤ B2)
    (hq : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ s, HasDerivAt (q i) (d i z) z)
    (hd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ s, HasDerivAt (d i) (e i z) z)
    (h0 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ s, |q i z| ≤ 1)
    (h1 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ s, |d i z| ≤ B1)
    (h2 : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i ∈ s, |e i z| ≤ B2) :
    |symmetricDifference (fun z => ∏ i ∈ s, q i z)| ≤
      s.card * (s.card * B1 ^ 2 + B2) := by
  apply symmetric_difference_abs_bound
  · positivity
  · intro z hz
    exact finite_product_hasDerivAt s q d z (hq z hz)
  · intro z hz
    exact finite_product_first_hasDerivAt s q d e z (hq z hz) (hd z hz)
  · intro z hz
    exact finite_product_second_abs_bound s q d e z hB1 hB2
      (h0 z hz) (h1 z hz) (h2 z hz)

end

section
variable {n : ℕ} (a V η M N : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (i : Fin n) (z : ℝ)

/-- Actual first latent-direction derivative of an observation's response mass. -/
def patchFactorFirst (_V η : ℝ) (g w : Fin n → ℝ)
    (y : Fin n → Fin 3) (i : Fin n) (z : ℝ) : ℝ :=
  (η * w i) * ternaryMeanDerivative a (g i + η * w i * z) (y i)

/-- Actual second latent-direction derivative of that response mass. -/
def patchFactorSecond
    (_z : ℝ) : ℝ :=
  (η * w i) ^ 2 * ternaryMeanSecondDerivative a (y i)

/-- The quadratic-in-count Taylor bound for the actual response product. -/
theorem patch_product_symmetric_difference_bound
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hw : ∀ i, |w i| ≤ 1)
    (hq : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |ternaryMass a (g i + η * w i * z) V (y i)| ≤ 1)
    (hfirst : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |ternaryMeanDerivative a (g i + η * w i * z) (y i)| ≤ M)
    (hsecond : ∀ i, |ternaryMeanSecondDerivative a (y i)| ≤ N) :
    |symmetricDifference (patchResponseProduct a V η g w y)| ≤
      ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 := by
  have hd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |patchFactorFirst a V η g w y i z| ≤ |η| * M := by
    intro z hz i
    unfold patchFactorFirst
    rw [abs_mul, abs_mul]
    apply LE.le.trans_eq (mul_le_mul (mul_le_mul_of_nonneg_left (hw i) (abs_nonneg η))
      (hfirst z hz i) (abs_nonneg _) (by positivity))
    ring
  have he : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |patchFactorSecond a η w y i z| ≤ η ^ 2 * N := by
    intro z _ i
    unfold patchFactorSecond
    rw [abs_mul, abs_pow, abs_mul, mul_pow, sq_abs]
    have hwi : |w i| ^ 2 ≤ 1 := by nlinarith [hw i, abs_nonneg (w i)]
    apply LE.le.trans_eq (mul_le_mul (mul_le_mul_of_nonneg_left hwi (sq_nonneg η))
      (hsecond i) (abs_nonneg _) (by positivity))
    ring
  have h := finite_product_symmetric_difference_bound
    (Finset.univ : Finset (Fin n))
    (fun i z => ternaryMass a (g i + η * w i * z) V (y i))
    (patchFactorFirst a V η g w y) (patchFactorSecond a η w y) (by positivity) (by positivity)
    (fun z _ i _ => by
      have hx : HasDerivAt (fun u : ℝ => g i + η * w i * u) (η * w i) z := by
        simpa using ((hasDerivAt_id z).const_mul (η * w i)).const_add (g i)
      have h := (ternary_hasDerivAt_mean a (g i + η * w i * z) V (y i)).comp z hx
      exact h.congr_deriv (by unfold patchFactorFirst; ring))
    (fun z _ i _ => by
      have hx : HasDerivAt (fun u : ℝ => g i + η * w i * u) (η * w i) z := by
        simpa using ((hasDerivAt_id z).const_mul (η * w i)).const_add (g i)
      exact (((ternary_hasDerivAt_mean_derivative a (g i + η * w i * z) (y i)).comp z hx).const_mul
        (η * w i)).congr_deriv (by unfold patchFactorSecond; ring))
    (fun z hz i _ => hq z hz i) (fun z hz i _ => hd z hz i) (fun z hz i _ => he z hz i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  convert h using 1
  · rfl
  grind

end

section
variable {n : ℕ} {a V η z M N B : ℝ} {g w : Fin n → ℝ} {y : Fin n → Fin 3} (hn : 1 ≤ n)
  (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B)
  (hw : ∀ i, |w i| ≤ 1)
include hB hw

/-- The variance correction grows at most linearly in the patch count. -/
theorem patch_variance_correction_abs_bound
    (hq : ∀ i, |ternaryMass a (g i + η * w i * z) V (y i)| ≤ 1)
    (hvariance : ∀ i, |ternaryVarianceDerivative a (y i)| ≤ B) :
    |∑ i, (w i) ^ 2 * patchVarianceTerm a V η g w y z i| ≤ n * B := by
  calc
    _ ≤ _ :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := by
      apply Finset.sum_le_sum
      intro i _
      unfold patchVarianceTerm
      rw [abs_mul, abs_pow, abs_mul]
      have hwi : |w i| ^ 2 ≤ 1 := by bound
      calc
        _ ≤ _ := mul_le_mul hwi
          (mul_le_mul (hvariance i) (abs_finite_product_le_one (fun k _ => hq k)) (abs_nonneg _) hB)
          (by positivity) (by norm_num)
        _ = B := by ring
    _ = _ := by simp

include hn hz hM hN

end

variable (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (p C : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) {K a f ρ : ℝ}
  (ha : 0 < a) (V η : ℝ) {z M N B c : ℝ} {g w : Fin n → ℝ} {y : Fin n → Fin 3}

/-- A uniform positive mass bound propagates to the actual product denominator. -/
theorem patch_response_lower_bound
    (hc : 0 ≤ c)
    (hq : ∀ i, c ≤ ternaryMass a (g i + η * w i * z) V (y i)) :
    c ^ n ≤ patchResponseProduct a V η g w y z := by
  refine Eq.trans_le ?_ (Finset.prod_le_prod₀ (fun _ _ => hc) (fun i _ => hq i))
  simp

/-- Explicit score-square bound for `n` observations in the patch. It displays
both the polynomial count factor and the exponential likelihood denominator. -/
theorem patch_score_square_bound
    (hn : 1 ≤ n)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i, |w i| ≤ 1)
    (hq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |ternaryMass a (g i + η * w i * u) V (y i)| ≤ 1)
    (hfirst : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |ternaryMeanDerivative a (g i + η * w i * u) (y i)| ≤ M)
    (hsecond : ∀ i, |ternaryMeanSecondDerivative a (y i)| ≤ N)
    (hvariance : ∀ i, |ternaryVarianceDerivative a (y i)| ≤ B)
    (hlower : ∀ i, c ≤ ternaryMass a (g i + η * w i * z) V (y i)) :
    (patchObservableScore a V η g w y z) ^ 2 ≤
      (M ^ 2 + N + B) ^ 2 * (n : ℝ) ^ 4 * η ^ 4 / c ^ (2 * n) := by
  have hnum :
      |patchScoreNumerator a V η g w y z| ≤
        (M ^ 2 + N + B) * (n : ℝ) ^ 2 * η ^ 2 := by
    have hD := patch_product_symmetric_difference_bound a V η M N g w y hM hN
      hw hq hfirst hsecond
    have hV := patch_variance_correction_abs_bound hB hw (hq z hz) hvariance
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hNB : (n : ℝ) * (N + B) ≤ (n : ℝ) ^ 2 * (N + B) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have htriangle : |patchScoreNumerator a V η g w y z| ≤
        |symmetricDifference (patchResponseProduct a V η g w y)| +
          η ^ 2 * |∑ i, (w i) ^ 2 * patchVarianceTerm a V η g w y z i| := by
      unfold patchScoreNumerator
      have h := abs_sub_le (symmetricDifference (patchResponseProduct a V η g w y)) 0
        (η ^ 2 * ∑ i, (w i) ^ 2 * patchVarianceTerm a V η g w y z i)
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_pow, sq_abs] at h
      exact h
    nlinarith
  have hden := patch_response_lower_bound n V η hc.le hlower
  have hL := (pow_pos hc n).trans_le hden
  have hscore : |patchObservableScore a V η g w y z| ≤
      (M ^ 2 + N + B) * (n : ℝ) ^ 2 * η ^ 2 / c ^ n := by
    unfold patchObservableScore
    rw [abs_div, abs_of_pos hL]
    gcongr
  have hs := mul_self_le_mul_self (abs_nonneg _) hscore
  rw [← sq, sq_abs] at hs
  convert hs using 1
  rw [show 2 * n = n * 2 by omega, pow_mul]
  ring

/-- The precise polynomial/denominator score bound implies the `C^k*eta^4`
bound used in the paper, with an explicit constant depending only on `K,c`. -/
theorem score_bound_exponential_absorption {η r : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hr : r ^ 2 ≤ K ^ 2 * (n : ℝ) ^ 4 * η ^ 4 / c ^ (2 * n)) :
    r ^ 2 ≤ (16 * max 1 (K ^ 2) / c ^ 2) ^ n * η ^ 4 := by
  have hK : K ^ 2 ≤ (max 1 (K ^ 2)) ^ n := (le_max_right 1 (K ^ 2)).trans (by
      bound)
  have hn4 : (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ n := by
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 4
    apply LE.le.trans_eq h
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hnum : K ^ 2 * (n : ℝ) ^ 4 * η ^ 4 ≤
      (max 1 (K ^ 2)) ^ n * (16 : ℝ) ^ n * η ^ 4 := by
    gcongr
  apply le_trans hr
  apply LE.le.trans_eq (div_le_div_of_nonneg_right hnum (by positivity))
  ring

/-- The binomial count law, represented by its actual finite masses. -/
def binomialCountMass (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

include hp hp1

variable {n}

/-- Weighted probability of a count at least two has quadratic small-mean
behavior. This is the count-tail bound used for the low-smoothness energy. -/
theorem binomial_count_tail_energy
    (hC : 0 ≤ C) (hmean : n * p ≤ 1) :
    (∑ k ∈ Finset.range (n + 1), if 2 ≤ k then binomialCountMass n p k * C ^ k else 0) ≤
      C ^ 2 * Real.exp C * (n * p) ^ 2 := by
  have hx : 0 ≤ C * n * p := by positivity
  have hterm (k : ℕ) : binomialCountMass n p k * C ^ k ≤
      (C * n * p) ^ k / (k.factorial : ℝ) := by
    have hremaining : (1 - p) ^ (n - k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hchoose := Nat.choose_le_pow_div (α := ℝ) k n
    calc
      _ ≤ ((n.choose k : ℝ) * p ^ k * 1) * C ^ k := by
        unfold binomialCountMass
        gcongr
      _ ≤ (((n : ℝ) ^ k / (k.factorial : ℝ)) * p ^ k * 1) * C ^ k := by gcongr
      _ = _ := by ring
  trans ∑ k ∈ Finset.range (n + 1), if 2 ≤ k then (C * n * p) ^ k / (k.factorial : ℝ) else 0
  · bound
  trans ∑ k ∈ Finset.range (n + 2), if 2 ≤ k then (C * n * p) ^ k / (k.factorial : ℝ) else 0
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)
  trans (C * n * p) ^ 2 * Real.exp (C * n * p)
  · let x := (C * (↑n)) * p
    rw [Nat.add_comm, Finset.sum_range_add]
    have hsmall : (∑ k ∈ Finset.range 2, if 2 ≤ k then x ^ k / (k.factorial : ℝ) else 0) = 0 := by
      norm_num [Finset.sum_range_succ]
    rw [hsmall, zero_add]
    simp only [show ∀ k : ℕ, 2 ≤ 2 + k by omega, ↓reduceIte]
    calc
      _ ≤ ∑ k ∈ Finset.range n, x ^ 2 * (x ^ k / (k.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        have hfac : (k.factorial : ℝ) ≤ ((2 + k).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (show k ≤ 2 + k by omega)
        calc
          _ ≤ x ^ (2 + k) / (k.factorial : ℝ) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hfac
          _ = _ := by ring
      _ = x ^ 2 * (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ x ^ 2 * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx n) (sq_nonneg x)
  have hexp : Real.exp (C * n * p) ≤ Real.exp C := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hmean hC]
  nlinarith

omit hp hp1
include ha

/-- Uniform regression-direction derivative bound on an admissible bounded field. -/
theorem ternary_mean_derivative_abs_bound (hρ : 0 ≤ ρ)
    (hf : |f| ≤ ρ) {y : Fin 3} :
    |ternaryMeanDerivative a f y| ≤ (2 * ρ + a) / a ^ 2 := by
  have ha2 := sq_pos_of_pos ha
  have hA : 0 ≤ 2 * ρ + a := by positivity
  have hm : |2 * f - a| ≤ 2 * ρ + a := by
    grind
  have hp : |2 * f + a| ≤ 2 * ρ + a := by
    grind
  fin_cases y
  · change |(2 * f - a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    bound
  · change |-(2 * f) / a ^ 2| ≤ _
    rw [abs_div, abs_neg, abs_mul, abs_of_pos ha2]
    norm_num
    bound
  · change |(2 * f + a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    bound

/-- Uniform second derivative bound, independent of the regression value. -/
theorem ternary_mean_second_derivative_abs_bound {y : Fin 3} :
    |ternaryMeanSecondDerivative a y| ≤ 2 / a ^ 2 := by
  fin_cases y
  · change |1 / a ^ 2| ≤ _
    grind
  · change |-2 / a ^ 2| ≤ _
    grind
  · change |1 / a ^ 2| ≤ _
    grind

/-- Uniform variance derivative bound. -/
theorem ternary_variance_derivative_abs_bound {y : Fin 3} :
    |ternaryVarianceDerivative a y| ≤ 1 / a ^ 2 := by
  have ha2 := sq_pos_of_pos ha
  fin_cases y
  · change |1 / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2), abs_one]
    bound
  · change |-1 / a ^ 2| ≤ _
    grind
  · change |1 / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2), abs_one]
    bound

variable (a g w)

/-- Response-averaged squared observable patch score. -/
def patchExpectedScoreEnergy (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3,
    patchResponseProduct a V η g w y z * (patchObservableScore a V η g w y z) ^ 2

variable (ρ c)

/-- An explicit exponential constant for the admissible ternary score bound. -/
def ternaryScoreExponentialConstant : ℝ :=
  16 * max 1 ((((2 * ρ + a) / a ^ 2) ^ 2 + 3 / a ^ 2) ^ 2) / c ^ 2

omit ha

/-- Exact zero-count energy cancellation. -/
theorem patch_expected_score_energy_zero (g w : Fin 0 → ℝ) :
    patchExpectedScoreEnergy a V η g w z = 0 := by
  unfold patchExpectedScoreEnergy
  apply Finset.sum_eq_zero
  intro y _
  simp [patchObservableScore, patch_score_cancel_zero a V η g w y z (fun i => Fin.elim0 i)]

/-- The binomial count-tail bound integrates any countwise exponential energy
bound that vanishes at counts zero and one. -/
theorem binomial_collision_energy_bound {e : ℕ → ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hmean : n * p ≤ 1)
    (he0 : e 0 = 0) (he1 : e 1 = 0)
    (he : ∀ k, 2 ≤ k → e k ≤ C ^ k * η ^ 4) :
    (∑ k ∈ Finset.range (n + 1), binomialCountMass n p k * e k) ≤
      C ^ 2 * Real.exp C * η ^ 4 * (n * p) ^ 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        if 2 ≤ k then binomialCountMass n p k * (C ^ k * η ^ 4) else 0 := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : 2 ≤ k
      · rw [if_pos hk]
        exact mul_le_mul_of_nonneg_left (he k hk) (by
            unfold binomialCountMass
            positivity)
      · rw [if_neg hk]
        have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl <;> simp [he0, he1]
    _ = η ^ 4 * (∑ k ∈ Finset.range (n + 1),
        if 2 ≤ k then binomialCountMass n p k * C ^ k else 0) := by
      rw [Finset.mul_sum]
      grind
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (binomial_count_tail_energy p C hp hp1 hC hmean) (by positivity)
    _ = _ := by ring

end NearlyMinimax
