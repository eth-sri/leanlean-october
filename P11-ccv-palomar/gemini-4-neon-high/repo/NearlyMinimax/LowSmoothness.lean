module

public import NearlyMinimax.Ternary

@[expose] public section

namespace NearlyMinimax
noncomputable section

def activationPriorMass (t : ℝ) : Fin 3 → ℝ := ![t / 2, 1 - t, t / 2]
def activationPriorDerivative : Fin 3 → ℝ := ![(1 / 2 : ℝ), -1, 1 / 2]

theorem activation_prior_nonnegative (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ y, 0 ≤ activationPriorMass t y := fun y => by
  fin_cases y <;> simp [activationPriorMass] <;> linarith

theorem activation_prior_hasDerivAt (t : ℝ) (y : Fin 3) :
    HasDerivAt (fun u => activationPriorMass u y) (activationPriorDerivative y) t := by
  fin_cases y
  · exact (hasDerivAt_id t).div_const 2
  · change HasDerivAt (fun u => 1 - u) (-1) t
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
  · exact (hasDerivAt_id t).div_const 2

def activationProductPrior (m : ℕ) (t : ℝ) (ξ : Fin m → Fin 3) : ℝ :=
  ∏ j, activationPriorMass t (ξ j)

def activationProductPriorDerivative (m : ℕ) (t : ℝ) (ξ : Fin m → Fin 3) : ℝ :=
  ∑ j, activationPriorDerivative (ξ j) *
    ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k)

theorem activation_product_prior_normalized (m : ℕ) (t : ℝ) :
    ∑ ξ, activationProductPrior m t ξ = 1 := by
  unfold activationProductPrior; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => by simp [Fin.sum_univ_succ, activationPriorMass]; ring

theorem activation_product_prior_hasDerivAt (m : ℕ) (t : ℝ) (ξ : Fin m → Fin 3) :
    HasDerivAt (fun u => activationProductPrior m u ξ) (activationProductPriorDerivative m t ξ) t := by
  simpa [activationProductPrior, activationProductPriorDerivative, smul_eq_mul, mul_comm] using
    HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin m))) fun j _ => activation_prior_hasDerivAt t (ξ j)

def latentDifference (m : ℕ) (j : Fin m) (F : (Fin m → Fin 3) → ℝ) (ξ : Fin m → Fin 3) : ℝ :=
  (1 / 2 : ℝ) * F (Function.update ξ j 2) + (1 / 2 : ℝ) * F (Function.update ξ j 0) - F (Function.update ξ j 1)

def symmetricDifference (H : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * H 1 + (1 / 2 : ℝ) * H (-1) - H 0

def patchResponseProduct (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ) : ℝ :=
  ∏ i, ternaryMass a (g i + η * w i * z) V (y i)

def patchVarianceTerm (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ) (i : Fin n) : ℝ :=
  ternaryVarianceDerivative a (y i) *
    ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k + η * w k * z) V (y k)

def patchScoreNumerator (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ) : ℝ :=
  symmetricDifference (patchResponseProduct n a V η g w y) -
    η ^ 2 * ∑ i, (w i) ^ 2 * patchVarianceTerm n a V η g w y z i

def patchObservableScore (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ) : ℝ :=
  patchScoreNumerator n a V η g w y z / patchResponseProduct n a V η g w y z

theorem patch_response_normalized (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (z : ℝ) (ha : a ≠ 0) :
    ∑ y, patchResponseProduct n a V η g w y z = 1 := by
  unfold patchResponseProduct; rw [← Fintype.prod_sum]; simp [ternary_normalized a _ V ha]

theorem patch_score_cancel_zero (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (y : Fin n → Fin 3) (z : ℝ)
    (hw : ∀ i, w i = 0) : patchScoreNumerator n a V η g w y z = 0 := by
  simp [patchScoreNumerator, symmetricDifference, patchResponseProduct, hw]; ring

theorem patch_score_cancel_singleton (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ)
    (y : Fin n → Fin 3) (z : ℝ) (ha : a ≠ 0) (i : Fin n) (hw : ∀ k, k ≠ i → w k = 0) :
    patchScoreNumerator n a V η g w y z = 0 := by
  have hprod (u : ℝ) : patchResponseProduct n a V η g w y u =
      ternaryMass a (g i + η * w i * u) V (y i) *
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k) V (y k) := by
    unfold patchResponseProduct; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact congrArg _ (Finset.prod_congr rfl fun k hk => by rw [hw k (Finset.ne_of_mem_erase hk)]; simp)
  have hterm : ∑ k, (w k) ^ 2 * patchVarianceTerm n a V η g w y z k =
      (w i) ^ 2 * (ternaryVarianceDerivative a (y i) *
        ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k) V (y k)) := by
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [hw k hki]) (by simp)]
    unfold patchVarianceTerm
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun k hk => by simp [hw k (Finset.ne_of_mem_erase hk)]))
  unfold patchScoreNumerator symmetricDifference
  rw [hterm, hprod 1, hprod (-1), hprod 0]
  simp only [mul_one, mul_neg_one, mul_zero, add_zero]
  have hheat := ternary_finite_difference a (g i) V η (w i) ha (y i)
  simp only [sub_eq_add_neg] at hheat
  linear_combination (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k) V (y k)) * hheat

theorem patch_variance_term_sum_zero (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (z : ℝ) (i : Fin n) :
    ∑ y : Fin n → Fin 3, patchVarianceTerm n a V η g w y z i = 0 := by
  have heq (y : Fin n → Fin 3) : patchVarianceTerm n a V η g w y z i =
      ∏ k : Fin n, if k = i then ternaryVarianceDerivative a (y k) else ternaryMass a (g k + η * w k * z) V (y k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
    exact congrArg _ (Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)])
  simp_rw [heq]
  rw [← Fintype.prod_sum fun k (yk : Fin 3) => if k = i then ternaryVarianceDerivative a yk else ternaryMass a (g k + η * w k * z) V yk]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Fin.sum_univ_succ, ternaryVarianceDerivative]; ring)

def finiteResponseLikelihood (m n : ℕ) (a V : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ)
    (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) : ℝ := ∏ i, ternaryMass a (f ξ i) V (y i)

def finiteResponseVarianceTerm (m n : ℕ) (a V : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ)
    (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) (i : Fin n) : ℝ :=
  ternaryVarianceDerivative a (y i) *
    ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (f ξ k) V (y k)

theorem finite_response_variance_hasDerivAt (m n : ℕ) (a V : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) :
    HasDerivAt (fun W => finiteResponseLikelihood m n a W f ξ y)
      (∑ i, finiteResponseVarianceTerm m n a V f ξ y i) V := by
  simpa [finiteResponseLikelihood, finiteResponseVarianceTerm, smul_eq_mul, mul_comm] using
    HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin n))) fun i _ => ternary_hasDerivAt_variance a (f ξ i) V (y i)

def finiteExperimentExpectation (m n : ℕ) (a v η t : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (T : (Fin n → Fin 3) → ℝ) : ℝ :=
  ∑ ξ, activationProductPrior m t ξ * ∑ y, finiteResponseLikelihood m n a (v - η ^ 2 * t) f ξ y * T y

def finiteExperimentScoreNumerator (m n : ℕ) (a V η : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) : ℝ :=
  (∑ j, latentDifference m j (fun ξ' => finiteResponseLikelihood m n a V f ξ' y) ξ) -
    η ^ 2 * ∑ i, finiteResponseVarianceTerm m n a V f ξ y i

def finiteExperimentScore (m n : ℕ) (a V η : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) : ℝ :=
  finiteExperimentScoreNumerator m n a V η f ξ y / finiteResponseLikelihood m n a V f ξ y

theorem finite_experiment_observable_score_hasDerivAt (m n : ℕ) (a v η t : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (T : (Fin n → Fin 3) → ℝ)
    (hpositive : ∀ ξ y, 0 < finiteResponseLikelihood m n a (v - η ^ 2 * t) f ξ y) :
    HasDerivAt (fun u => finiteExperimentExpectation m n a v η u f T)
      (∑ ξ : Fin m → Fin 3, activationProductPrior m t ξ *
        ∑ y : Fin n → Fin 3, finiteResponseLikelihood m n a (v - η ^ 2 * t) f ξ y *
          T y * finiteExperimentScore m n a (v - η ^ 2 * t) η f ξ y) t := by
  let V := v - η ^ 2 * t
  let L := finiteResponseLikelihood m n a V f
  let U := fun ξ y => ∑ i, finiteResponseVarianceTerm m n a V f ξ y i
  have hV : HasDerivAt (fun u : ℝ => v - η ^ 2 * u) (-η ^ 2) t :=
    ((hasDerivAt_const t v).sub ((hasDerivAt_id t).const_mul (η ^ 2))).congr_deriv (by ring)
  have hF (ξ : Fin m → Fin 3) :
      HasDerivAt (fun u => ∑ y : Fin n → Fin 3, finiteResponseLikelihood m n a (v - η ^ 2 * u) f ξ y * T y)
        (-η ^ 2 * ∑ y : Fin n → Fin 3, U ξ y * T y) t := by
    refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Fin 3))) fun y _ =>
      ((finite_response_variance_hasDerivAt m n a V f ξ y).comp t hV).mul_const (T y)).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [U, V]; ring
  refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m → Fin 3))) fun ξ _ =>
    (activation_product_prior_hasDerivAt m t ξ).mul (hF ξ)).congr_deriv ?_
  have hprior : (∑ ξ : Fin m → Fin 3, activationProductPriorDerivative m t ξ * (∑ y, L ξ y * T y)) =
      ∑ ξ : Fin m → Fin 3, activationProductPrior m t ξ * ∑ j, latentDifference m j (fun ξ' => ∑ y, L ξ' y * T y) ξ := by
    have hcoord (j : Fin m) (F : (Fin m → Fin 3) → ℝ) :
        (∑ ξ : Fin m → Fin 3, activationPriorDerivative (ξ j) *
          (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k)) * F ξ) =
        ∑ ξ : Fin m → Fin 3, activationProductPrior m t ξ * latentDifference m j F ξ := by
      have hsum (r : Fin 3 → ℝ) (G : (Fin m → Fin 3) → ℝ) :
          (∑ ξ : Fin m → Fin 3, r (ξ j) * (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k)) * G ξ) =
          ∑ u : ({k : Fin m // k ≠ j} → Fin 3), (∏ k : {k : Fin m // k ≠ j}, activationPriorMass t (u k)) *
            ∑ z : Fin 3, r z * G ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) := by
        rw [← (Equiv.funSplitAt j (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
        have hrest (z : Fin 3) (u : {k : Fin m // k ≠ j} → Fin 3) :
            (∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t ((Equiv.funSplitAt j (Fin 3)).symm (z, u) k)) =
              ∏ k : {k : Fin m // k ≠ j}, activationPriorMass t (u k) := by
          rw [Finset.prod_subtype (p := fun k : Fin m => k ≠ j) _ (by simp [eq_comm])]
          exact Finset.prod_congr rfl fun k _ => by simp [Equiv.funSplitAt_symm_apply, k.property]
        simp_rw [hrest, Equiv.funSplitAt_symm_apply, dite_true]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [show ∀ ξ, activationProductPrior m t ξ = activationPriorMass t (ξ j) *
        ∏ k ∈ (Finset.univ : Finset (Fin m)).erase j, activationPriorMass t (ξ k) from
        fun ξ => (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm]
      rw [hsum activationPriorDerivative F, hsum (activationPriorMass t) (latentDifference m j F)]
      refine Finset.sum_congr rfl fun u _ => congrArg _ ?_
      have hD (z : Fin 3) : latentDifference m j F ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) =
          ∑ z' : Fin 3, activationPriorDerivative z' * F ((Equiv.funSplitAt j (Fin 3)).symm (z', u)) := by
        have hupd (z' : Fin 3) : Function.update ((Equiv.funSplitAt j (Fin 3)).symm (z, u)) j z' =
            (Equiv.funSplitAt j (Fin 3)).symm (z', u) := funext fun k => by
          by_cases h : k = j
          · subst k; simp [Equiv.funSplitAt_symm_apply]
          · simp [Equiv.funSplitAt_symm_apply, h]
        simp [latentDifference, Fin.sum_univ_succ, activationPriorDerivative, hupd]; ring
      simp_rw [hD, ← Finset.sum_mul, show ∑ z : Fin 3, activationPriorMass t z = 1 by simp [Fin.sum_univ_succ, activationPriorMass]; ring, one_mul]
    let G (ξ : Fin m → Fin 3) := ∑ y, L ξ y * T y
    change (∑ ξ, activationProductPriorDerivative m t ξ * G ξ) = ∑ ξ, activationProductPrior m t ξ * ∑ j, latentDifference m j G ξ
    unfold activationProductPriorDerivative; simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hcoord j G
  change (∑ ξ, (activationProductPriorDerivative m t ξ * (∑ y, L ξ y * T y) +
      activationProductPrior m t ξ * (-η ^ 2 * ∑ y, U ξ y * T y))) = _
  rw [Finset.sum_add_distrib, hprior, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hDsum : (∑ j, latentDifference m j (fun ξ' => ∑ y, L ξ' y * T y) ξ) =
      ∑ y, (∑ j, latentDifference m j (fun ξ' => L ξ' y) ξ) * T y := by
    simp_rw [show ∀ j, latentDifference m j (fun ξ' => ∑ y, L ξ' y * T y) ξ =
      ∑ y, latentDifference m j (fun ξ' => L ξ' y) ξ * T y from fun j => by
      simp [latentDifference, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  rw [hDsum, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  dsimp [L, U, finiteExperimentScore, finiteExperimentScoreNumerator]
  have hL := (hpositive ξ y).ne'; field_simp; ring

theorem finite_response_normalized (m n : ℕ) (a V : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (ha : a ≠ 0) :
    ∑ y, finiteResponseLikelihood m n a V f ξ y = 1 := by
  unfold finiteResponseLikelihood; rw [← Fintype.prod_sum]; simp [ternary_normalized a _ V ha]

theorem finite_experiment_score_centered (m n : ℕ) (a V η : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ξ : Fin m → Fin 3) (ha : a ≠ 0)
    (hpositive : ∀ y, 0 < finiteResponseLikelihood m n a V f ξ y) :
    ∑ y : Fin n → Fin 3, finiteResponseLikelihood m n a V f ξ y * finiteExperimentScore m n a V η f ξ y = 0 := by
  have hnum (y : Fin n → Fin 3) : finiteResponseLikelihood m n a V f ξ y * finiteExperimentScore m n a V η f ξ y =
      finiteExperimentScoreNumerator m n a V η f ξ y := by
    unfold finiteExperimentScore; field_simp [(hpositive y).ne']
  simp_rw [hnum]; unfold finiteExperimentScoreNumerator
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  conv_lhs => rhs; arg 2; rw [Finset.sum_comm]
  have hD (j : Fin m) : ∑ y, latentDifference m j (fun ξ' => finiteResponseLikelihood m n a V f ξ' y) ξ = 0 := by
    unfold latentDifference
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [finite_response_normalized m n a V f _ ha]; ring
  have hV (i : Fin n) : ∑ y, finiteResponseVarianceTerm m n a V f ξ y i = 0 := by
    simpa [patchVarianceTerm, finiteResponseVarianceTerm] using patch_variance_term_sum_zero n a V 0 (f ξ) (fun _ => 0) 0 i
  simp [hD, hV]

def latentRegression (m n : ℕ) (η : ℝ) (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (ξ : Fin m → Fin 3) (i : Fin n) : ℝ := base i + η * ∑ j, w i j * ternaryValue 1 (ξ j)

def latentRegressionWithout (m n : ℕ) (η : ℝ) (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (ξ : Fin m → Fin 3) (j : Fin m) (i : Fin n) : ℝ :=
  base i + η * ∑ k ∈ (Finset.univ : Finset (Fin m)).erase j, w i k * ternaryValue 1 (ξ k)

private lemma latent_regression_update (m n : ℕ) (η : ℝ) (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (ξ : Fin m → Fin 3) (j : Fin m) (i : Fin n) (z : Fin 3) :
    latentRegression m n η base w (Function.update ξ j z) i =
      latentRegressionWithout m n η base w ξ j i + η * w i j * ternaryValue 1 z := by
  unfold latentRegression latentRegressionWithout
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  ring

theorem latent_regression_decomposition (m n : ℕ) (η : ℝ) (base : Fin n → ℝ)
    (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3) (j : Fin m) (i : Fin n) :
    latentRegression m n η base w ξ i =
      latentRegressionWithout m n η base w ξ j i + η * w i j * ternaryValue 1 (ξ j) := by
  simpa using latent_regression_update m n η base w ξ j i (ξ j)

theorem latent_regression_likelihood_difference (m n : ℕ) (a V η : ℝ)
    (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3)
    (j : Fin m) (y : Fin n → Fin 3) :
    latentDifference m j (fun ξ' => finiteResponseLikelihood m n a V (latentRegression m n η base w) ξ' y) ξ =
      symmetricDifference (patchResponseProduct n a V η (latentRegressionWithout m n η base w ξ j) (fun i => w i j) y) := by
  simp [latentDifference, finiteResponseLikelihood, symmetricDifference, patchResponseProduct, latent_regression_update, ternaryValue]

theorem latent_regression_variance_term (m n : ℕ) (a V η : ℝ)
    (base : Fin n → ℝ) (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3)
    (j : Fin m) (y : Fin n → Fin 3) (i : Fin n) :
    finiteResponseVarianceTerm m n a V (latentRegression m n η base w) ξ y i =
      patchVarianceTerm n a V η (latentRegressionWithout m n η base w ξ j) (fun k => w k j) y (ternaryValue 1 (ξ j)) i := by
  simp [finiteResponseVarianceTerm, patchVarianceTerm, latent_regression_decomposition m n η base w ξ j]

def finiteCoordinateScoreNumerator (m n : ℕ) (a V η : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ)
    (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) (j : Fin m) : ℝ :=
  latentDifference m j (fun ξ' => finiteResponseLikelihood m n a V f ξ' y) ξ -
    η ^ 2 * ∑ i, (w i j) ^ 2 * finiteResponseVarianceTerm m n a V f ξ y i

def finiteCoordinateScore (m n : ℕ) (a V η : ℝ) (f : (Fin m → Fin 3) → Fin n → ℝ)
    (w : Fin n → Fin m → ℝ) (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) (j : Fin m) : ℝ :=
  finiteCoordinateScoreNumerator m n a V η f w ξ y j / finiteResponseLikelihood m n a V f ξ y

theorem finite_experiment_score_decomposition (m n : ℕ) (a V η : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (ξ : Fin m → Fin 3) (y : Fin n → Fin 3) (hw : ∀ i, ∑ j, (w i j) ^ 2 = 1) :
    finiteExperimentScore m n a V η f ξ y = ∑ j, finiteCoordinateScore m n a V η f w ξ y j := by
  unfold finiteExperimentScore finiteCoordinateScore finiteExperimentScoreNumerator finiteCoordinateScoreNumerator
  rw [← Finset.sum_div]; congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hw, one_mul]))

theorem finite_coordinate_score_centered (m n : ℕ) (a V η : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (w : Fin n → Fin m → ℝ)
    (ξ : Fin m → Fin 3) (j : Fin m) (ha : a ≠ 0)
    (hpositive : ∀ y, 0 < finiteResponseLikelihood m n a V f ξ y) :
    ∑ y : Fin n → Fin 3, finiteResponseLikelihood m n a V f ξ y * finiteCoordinateScore m n a V η f w ξ y j = 0 := by
  have heq (y : Fin n → Fin 3) : finiteResponseLikelihood m n a V f ξ y * finiteCoordinateScore m n a V η f w ξ y j =
      finiteCoordinateScoreNumerator m n a V η f w ξ y j := by
    unfold finiteCoordinateScore; field_simp [(hpositive y).ne']
  simp_rw [heq]; unfold finiteCoordinateScoreNumerator latentDifference
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ i, ∑ y, finiteResponseVarianceTerm m n a V f ξ y i = 0 from fun i => by
    simpa [patchVarianceTerm, finiteResponseVarianceTerm] using patch_variance_term_sum_zero n a V 0 (f ξ) (fun _ => 0) 0 i]
  simp [finite_response_normalized m n a V f _ ha]; ring

theorem finite_experiment_joint_normalized (m n : ℕ) (a V t : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ha : a ≠ 0) :
    ∑ ξ : Fin m → Fin 3, ∑ y : Fin n → Fin 3, activationProductPrior m t ξ * finiteResponseLikelihood m n a V f ξ y = 1 := by
  simp_rw [← Finset.mul_sum, finite_response_normalized m n a V f _ ha, mul_one]
  exact activation_product_prior_normalized m t

theorem finite_experiment_joint_nonnegative (m n : ℕ) (a V t : ℝ)
    (f : (Fin m → Fin 3) → Fin n → ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hresponse : ∀ ξ i y, 0 ≤ ternaryMass a (f ξ i) V y) :
    ∀ ξ y, 0 ≤ activationProductPrior m t ξ * finiteResponseLikelihood m n a V f ξ y := fun ξ y =>
  mul_nonneg (Finset.prod_nonneg fun j _ => activation_prior_nonnegative t ht ht1 (ξ j))
    (Finset.prod_nonneg fun i _ => hresponse ξ i (y i))

end
end NearlyMinimax
