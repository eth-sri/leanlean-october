module

public import RoughRegime.Upper

@[expose] public section

noncomputable section
open Complex Metric

namespace RoughRegime.Cauchy

theorem norm_fderiv_le_div {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (hf : Differentiable ℂ f)
    (x : E) (R A : ℝ) (hR : 0 < R) (hbound : ∀ y ∈ closedBall x R, ‖f y‖ ≤ A) :
    ‖fderiv ℂ f x‖ ≤ A / R := by
  have hA : 0 ≤ A := (norm_nonneg (f x)).trans (hbound x (mem_closedBall_self hR.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hA hR.le) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let g : ℂ → F := fun z => f (x + z • v)
  have hg : Differentiable ℂ g := hf.comp ((differentiable_const x).add (differentiable_id.smul_const v))
  have hd : deriv g 0 = (fderiv ℂ f x) v := by
    have hline : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by simpa using (hf x).hasFDerivAt
    simpa [g, Function.comp_def] using (hfx.comp_hasDerivAt 0 hline).deriv
  have hc : ‖deriv g 0‖ ≤ A / (R / ‖v‖) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hR hvpos) hg.diffContOnCl fun z hz => ?_
    refine hbound _ ?_
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z‖ = R / ‖v‖ := by simpa [mem_sphere, dist_eq_norm] using hz
    change ‖x + z • v - x‖ ≤ R
    rw [add_sub_cancel_left, norm_smul, hz', div_mul_cancel₀ R hvpos.ne']
  rw [hd] at hc; convert hc using 1; field_simp

theorem iteratedFDeriv_closedBall_aux {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (f : E → F) (hf : AnalyticOnNhd ℂ f Set.univ)
    (x : E) (δ A : ℝ) (hδ : 0 < δ)
    (hbound : ∀ y ∈ closedBall x ((n : ℝ) * δ), ‖f y‖ ≤ A) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ A / δ ^ n := by
  induction n generalizing F A with
  | zero => simpa using hbound x (by simp)
  | succ n ih =>
    have hgbound : ∀ y ∈ closedBall x ((n : ℝ) * δ), ‖fderiv ℂ f y‖ ≤ A / δ := fun y hy =>
      norm_fderiv_le_div f (fun z => (hf z (Set.mem_univ _)).differentiableAt) y δ A hδ fun z hz =>
        hbound z <| by
          rw [mem_closedBall] at *
          have := dist_triangle z y x; push_cast; linarith
    have h := ih (A := A / δ) (fderiv ℂ f) hf.fderiv hgbound
    rw [norm_iteratedFDeriv_fderiv] at h
    convert h using 1; rw [pow_succ]; field_simp

theorem iteratedFDeriv_direction_bound {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (hn : 0 < n) (f : E → F) (hf : AnalyticOnNhd ℂ f Set.univ)
    (x : E) (ε A : ℝ) (hε : 0 < ε)
    (hbound : ∀ y ∈ ball x ε, ‖f y‖ ≤ A) (v : Fin n → E) :
    ‖iteratedFDeriv ℂ n f x v‖ ≤
      A * (n.factorial : ℝ) * (Real.exp 1 / ε) ^ n * ∏ i, ‖v i‖ := by
  have hA : 0 ≤ A := (norm_nonneg (f x)).trans (hbound x (mem_ball_self hε))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : ‖iteratedFDeriv ℂ n f x‖ ≤ A * ((n : ℝ) / ε) ^ n := by
    have hc : ContinuousAt (fun R : ℝ => A * ((n : ℝ) / R) ^ n) ε := by fun_prop (disch := positivity)
    have hl : Filter.Tendsto (fun R : ℝ => A * ((n : ℝ) / R) ^ n)
        (nhdsWithin ε (Set.Iio ε)) (nhds (A * ((n : ℝ) / ε) ^ n)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hε),
      (self_mem_nhdsWithin : Set.Iio ε ∈ nhdsWithin ε (Set.Iio ε))] with R hR hRε
    have h := iteratedFDeriv_closedBall_aux n f hf x (R / n) A (div_pos hR hnreal) fun y hy => by
      apply hbound; rw [mem_closedBall] at hy; rw [mem_ball]
      rw [mul_div_cancel₀ _ hnreal.ne'] at hy; exact hy.trans_lt hRε
    convert h using 1; simp_rw [div_pow]; field_simp
  have hfac : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp 1 ^ n := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
      (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
    rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_nat_mul]; simp] at h
    linarith
  have hfactor : A * ((n : ℝ) / ε) ^ n ≤ A * (n.factorial : ℝ) * (Real.exp 1 / ε) ^ n := by
    have h := mul_le_mul_of_nonneg_left hfac (div_nonneg hA (pow_nonneg hε.le n))
    convert h using 1 <;> rw [div_pow] <;> ring
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hnorm.trans hfactor) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end RoughRegime.Cauchy

namespace RoughRegime.ComplexDerivativeBridge
open RoughRegime.PolynomialDerivatives

def complexify {p : ℕ} (F : MvPolynomial (Fin p) ℝ) : MvPolynomial (Fin p) ℂ :=
  MvPolynomial.map Complex.ofRealHom F

lemma complexify_iteratedFDeriv {p r : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℂ r (fun x => MvPolynomial.eval x (complexify F))
        (fun j => (m j : ℂ)) (fun i j => (v i j : ℂ)) =
      (iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v : ℂ) := by
  classical
  have hcm : (fun x => MvPolynomial.eval x (complexify F)) =
      fun x => ∑ α ∈ F.support, (F.coeff α : ℂ) * monomialGen (Upper.exponentCoordinates α) x :=
    funext fun x => by
      rw [complexify, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      exact Finset.sum_congr rfl fun α _ => by
        rw [monomialGen, Upper.exponentCoordinates_prod_gen]; rfl
  rw [hcm, iteratedFDeriv_fun_sum_apply]
  · rw [polynomial_iteratedFDeriv_monomial_sum]
    simp only [sum_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hf : ContDiffAt ℂ r (monomialGen (Upper.exponentCoordinates α)) (fun j => (m j : ℂ)) :=
      (monomialGen_contDiff _).contDiffAt.of_le le_top
    change (iteratedFDeriv ℂ r ((F.coeff α : ℂ) • monomialGen (𝕜 := ℂ) _) _ _) = _
    rw [iteratedFDeriv_const_smul_apply hf, smul_apply, smul_eq_mul]
    congr 1
    rw [monomialGen_iteratedFDeriv, monomial_iteratedFDeriv]
    simp only [Complex.ofReal_sum, Complex.ofReal_prod]
    exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl
  · intro α _
    exact (contDiff_const.mul (monomialGen_contDiff (Upper.exponentCoordinates α))).contDiffAt.of_le le_top

theorem real_polynomial_derivative_bound {p r : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (m : Fin p → ℝ) (ε A : ℝ) (hε : 0 < ε)
    (hbound : ∀ y : Fin p → ℂ, ‖y - (fun j => (m j : ℂ))‖ < ε →
      ‖MvPolynomial.eval y (complexify F)‖ ≤ A)
    (hr : 0 < r) (v : Fin r → Fin p → ℝ) :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v‖ ≤
      A * (r.factorial : ℝ) * (Real.exp 1 / ε) ^ r * ∏ i, ‖v i‖ := by
  have hc := Cauchy.iteratedFDeriv_direction_bound r hr _ (AnalyticOnNhd.eval_mvPolynomial (complexify F))
    (fun j => (m j : ℂ)) ε A hε (fun y hy => hbound y (by simpa [mem_ball, dist_eq_norm] using hy))
    (fun i j => (v i j : ℂ))
  have hn (w : Fin p → ℝ) : ‖fun j => (w j : ℂ)‖ = ‖w‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
        rw [Complex.norm_real]; exact norm_le_pi_norm w j)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
        simpa only [Complex.norm_real] using norm_le_pi_norm (fun j => (w j : ℂ)) j)
  rw [complexify_iteratedFDeriv, Complex.norm_real] at hc
  simpa only [hn] using hc

theorem real_polynomial_derivative_norm_bound {p r : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (m : Fin p → ℝ) (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A)
    (hbound : ∀ y : Fin p → ℂ, ‖y - (fun j => (m j : ℂ))‖ < ε →
      ‖MvPolynomial.eval y (complexify F)‖ ≤ A) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m‖ ≤
      A * (r.factorial : ℝ) * (Real.exp 1 / ε) ^ r :=
  ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    (real_polynomial_derivative_bound F m ε A hε hbound hr)

end RoughRegime.ComplexDerivativeBridge
