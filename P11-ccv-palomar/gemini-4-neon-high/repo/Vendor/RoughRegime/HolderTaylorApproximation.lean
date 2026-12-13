module

public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set MvPolynomial
open scoped BigOperators ContDiff ENNReal

namespace RoughRegime.Model

abbrev Covariate (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cube (d : ℕ) : Set (Covariate d) := {x | ∀ j, x j ∈ Icc (0 : ℝ) 1}

def holderOrder (t : ℝ) : ℕ := Nat.ceil t - 1

def holderExponent (t : ℝ) : ℝ := t - holderOrder t

def coordinateDerivative {d : ℕ} (f : Covariate d → ℝ) (q : ℕ)
    (σ : Fin q → Fin d) (x : Covariate d) : ℝ :=
  iteratedFDerivWithin ℝ q f (cube d) x fun j ↦ EuclideanSpace.single (σ j) 1

def derivativeSup {d : ℕ} (f : Covariate d → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ (q : ℕ) (_ : q ≤ k) (σ : Fin q → Fin d) (x : Covariate d) (_ : x ∈ cube d),
    ENNReal.ofReal |coordinateDerivative f q σ x|

def holderSeminorm {d : ℕ} (f : Covariate d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (σ : Fin (holderOrder t) → Fin d) (x : Covariate d) (_ : x ∈ cube d)
    (y : Covariate d) (_ : y ∈ cube d) (_ : x ≠ y),
    ENNReal.ofReal (|coordinateDerivative f (holderOrder t) σ x -
      coordinateDerivative f (holderOrder t) σ y| / ‖x - y‖ ^ holderExponent t)

def holderNorm {d : ℕ} (f : Covariate d → ℝ) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) then
    derivativeSup f (holderOrder t) + holderSeminorm f t else ∞

def holderBall {d : ℕ} (t H : ℝ) : Set (Covariate d → ℝ) :=
  {f | holderNorm f t ≤ ENNReal.ofReal H}

variable {d : ℕ}

theorem holderExponent_pos {t : ℝ} (ht : 0 < t) : 0 < holderExponent t := by
  have hc : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht
  unfold holderExponent holderOrder
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ht.le]

theorem convex_cube (d : ℕ) : Convex ℝ (cube d) := fun x hx y hy a b ha hb hab j =>
  ⟨add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1), by
    change a * x j + b * y j ≤ 1; nlinarith [(hx j).2, (hy j).2]⟩

theorem uniqueDiffOn_cube (d : ℕ) : UniqueDiffOn ℝ (cube d) := by
  refine uniqueDiffOn_convex (convex_cube d) ⟨WithLp.toLp 2 fun _ => (1 / 2 : ℝ),
    mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)) fun x hx j => ?_⟩
  have h : |x j - 1 / 2| < 1 / 2 :=
    (PiLp.norm_apply_le (x - WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) j).trans_lt
      (by simpa [dist_eq_norm] using hx)
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem coordinateDerivative_eq_iteratedFDeriv (f : Covariate d → ℝ)
    (q : ℕ) (σ : Fin q → Fin d) (x : Covariate d) (hx : x ∈ cube d)
    (hf : ContDiffAt ℝ q f x) :
    coordinateDerivative f q σ x =
      iteratedFDeriv ℝ q f x fun j => EuclideanSpace.single (σ j) 1 := by
  rw [coordinateDerivative, iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cube d) hf hx]

theorem holderBall_regular (f : Covariate d → ℝ) (t H : ℝ) (hf : f ∈ holderBall t H) :
    0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) := by
  change holderNorm f t ≤ _ at hf
  unfold holderNorm at hf
  split_ifs at hf with h
  · exact h
  · exact (ENNReal.ofReal_ne_top (top_le_iff.mp hf)).elim

theorem holderBall_coordinate_modulus (f : Covariate d → ℝ) (t H : ℝ)
    (hH : 0 ≤ H) (hf : f ∈ holderBall t H) (σ : Fin (holderOrder t) → Fin d)
    (x y : Covariate d) (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |coordinateDerivative f (holderOrder t) σ x - coordinateDerivative f (holderOrder t) σ y| ≤
      H * ‖x - y‖ ^ holderExponent t := by
  by_cases he : x = y
  · subst y; simpa using mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x - x)) _)
  · have hreg := holderBall_regular f t H hf
    have hsem : holderSeminorm f t ≤ ENNReal.ofReal H := by
      change holderNorm f t ≤ _ at hf
      unfold holderNorm at hf; rw [ite_eq_left hreg] at hf; exact le_add_self.trans hf
    have hp : ENNReal.ofReal (|coordinateDerivative f (holderOrder t) σ x -
        coordinateDerivative f (holderOrder t) σ y| / ‖x - y‖ ^ holderExponent t) ≤
        holderSeminorm f t :=
      le_iSup_of_le σ <| le_iSup_of_le x <| le_iSup_of_le hx <|
        le_iSup_of_le y <| le_iSup_of_le hy <| le_iSup_of_le he le_rfl
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp
      ((ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans hsem))

theorem holderBall_spatial_modulus (f : Covariate d → ℝ) (t H : ℝ)
    (hH : 0 ≤ H) (hf : f ∈ holderBall t H) (x y : Covariate d)
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f x - f y| ≤ ((d : ℝ) + 1) * H * ‖x - y‖ ^ min t 1 := by
  classical
  have hreg := holderBall_regular f t H hf
  by_cases ht : t ≤ 1
  · have hk : holderOrder t = 0 := by
      have := Nat.ceil_le.mpr (by simpa using ht : t ≤ (1 : ℕ))
      unfold holderOrder; omega
    have hb := holderBall_coordinate_modulus f t H hH hf
      (fun i => Fin.elim0 (hk ▸ i)) x y hx hy
    have h0 : ∀ σ z, coordinateDerivative f (holderOrder t) σ z = f z := fun σ z => by
      generalize holderOrder t = q at σ hk; subst hk; rfl
    rw [h0, h0] at hb
    simp only [holderExponent, hk, min_eq_left ht, sub_zero, Nat.cast_zero] at hb ⊢
    exact hb.trans <| mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hk : 1 ≤ holderOrder t := by
      have := Nat.lt_ceil.mpr (by simpa using lt_of_not_ge ht : ((1 : ℕ) : ℝ) < t)
      unfold holderOrder; omega
    have hsup : derivativeSup f (holderOrder t) ≤ ENNReal.ofReal H := by
      change holderNorm f t ≤ _ at hf
      unfold holderNorm at hf; rw [ite_eq_left hreg] at hf; exact le_self_add.trans hf
    have hbound : ∀ z ∈ cube d, ‖fderivWithin ℝ f (cube d) z‖ ≤ (d : ℝ) * H := fun z hz => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin d => ‖v‖ * H) fun i _ => ?_).trans_eq (by simp; ring)
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      have hbi : |fderivWithin ℝ f (cube d) z (EuclideanSpace.single i 1)| ≤ H := by
        have hp : ENNReal.ofReal |coordinateDerivative f 1 (fun _ => i) z| ≤
            derivativeSup f (holderOrder t) :=
          le_iSup_of_le 1 <| le_iSup_of_le hk <| le_iSup_of_le _ <| le_iSup_of_le z <| le_iSup_of_le hz le_rfl
        simpa only [coordinateDerivative, iteratedFDerivWithin_one_apply ((uniqueDiffOn_cube d) z hz)]
          using (ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans hsup)
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (by simpa only [Real.norm_eq_abs] using hbi) (abs_nonneg _) (norm_nonneg _)
    have hlip := (convex_cube d).norm_image_sub_le_of_norm_fderivWithin_le
      (hreg.2.differentiableOn (by simpa using (by omega : holderOrder t ≠ 0))) hbound hy hx
    rw [Real.norm_eq_abs] at hlip
    rw [min_eq_right (le_of_not_ge ht), Real.rpow_one]
    exact hlip.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

lemma multilinear_coordinate_expansion {q : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ)
    (v : Fin q → Covariate d) :
    L v = ∑ σ : Fin q → Fin d, (∏ i, v i (σ i)) *
      L fun i => EuclideanSpace.single (σ i) (1 : ℝ) := by
  classical
  have hv : v = fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j (1 : ℝ) :=
    funext fun i => by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change L.toMultilinearMap (fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j (1 : ℝ)) = _
  rw [L.toMultilinearMap.map_sum]
  simp only [L.toMultilinearMap.map_smul_univ, smul_eq_mul]; rfl

def multilinearPolynomial {q : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ)
    (x : Covariate d) : MvPolynomial (Fin d) ℝ :=
  ∑ σ : Fin q → Fin d, C (L fun i => EuclideanSpace.single (σ i) 1) *
    ∏ i, (X (σ i) - C (x (σ i)))

def holderTaylorPolynomial (f : Covariate d → ℝ) (k : ℕ)
    (x : Covariate d) : MvPolynomial (Fin d) ℝ :=
  ∑ q ∈ Finset.range (k + 1), C ((q.factorial : ℝ)⁻¹) *
    multilinearPolynomial (iteratedFDerivWithin ℝ q f (cube d) x) x

theorem holderTaylorPolynomial_degree (f : Covariate d → ℝ) (k : ℕ)
    (x : Covariate d) : (holderTaylorPolynomial f k x).totalDegree ≤ k := by
  classical
  refine totalDegree_finsetSum_le fun q hq => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ => (totalDegree_sub_C_le _ _).trans (by rw [totalDegree_X])).trans (by simp)

lemma holderTaylorPolynomial_eval (f : Covariate d → ℝ) (k : ℕ) (x y : Covariate d) :
    MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f k x) =
      ∑ q ∈ Finset.range (k + 1), (q.factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ q f (cube d) x fun _ => y - x := by
  classical
  simp only [holderTaylorPolynomial, multilinearPolynomial, map_sum, map_mul, eval_C, map_prod,
    map_sub, eval_X]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1; rw [multilinear_coordinate_expansion]
  exact Finset.sum_congr rfl fun σ _ => by simp only [PiLp.sub_apply]; ring

lemma linePath_iteratedDerivWithin {k q : ℕ} (f : Covariate d → ℝ)
    (hf : ContDiffOn ℝ k f (cube d)) (hq : q ≤ k)
    (x y : Covariate d) (hx : x ∈ cube d) (hy : y ∈ cube d)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin q (f ∘ ContinuousAffineMap.lineMap x y) (Icc (0 : ℝ) 1) z =
      iteratedFDerivWithin ℝ q f (cube d) (ContinuousAffineMap.lineMap x y z) fun _ => y - x := by
  have hseries := ((hf.ftaylorSeriesWithin (uniqueDiffOn_cube d)).comp_continuousAffineMap
    (ContinuousAffineMap.lineMap x y)).mono fun w hw =>
      (convex_cube d).segment_subset hx hy (lineMap_mem_segment ℝ x y hw)
  have he := hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := q)
    (by exact_mod_cast hq) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hz
  simpa [iteratedDerivWithin, ftaylorSeriesWithin,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousAffineMap.coe_contLinear, AffineMap.lineMap_linear] using
    congrArg (fun L => L fun _ : Fin q => (1 : ℝ)) he.symm

theorem holderTaylorPolynomial_error (f : Covariate d → ℝ)
    (t H : ℝ) (hH : 0 ≤ H) (hf : f ∈ holderBall t H)
    (x y : Covariate d) (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (holderOrder t) x)| ≤
      ((d : ℝ) ^ holderOrder t * H / (holderOrder t).factorial) * ‖y - x‖ ^ t := by
  classical
  have hreg := holderBall_regular f t H hf
  cases hk : holderOrder t with
  | zero =>
    rw [holderTaylorPolynomial_eval]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedFDerivWithin_zero_apply]
    have hh := holderBall_coordinate_modulus f t H hH hf (fun i => Fin.elim0 (hk ▸ i)) y x hy hx
    have h0 : ∀ σ z, coordinateDerivative f (holderOrder t) σ z = f z := fun σ z => by
      generalize holderOrder t = q at σ hk; subst hk; rfl
    rw [h0, h0] at hh
    simpa [hk, holderExponent] using hh
  | succ n =>
    have hft : ContDiffOn ℝ (n + 1) f (cube d) := by simpa [hk] using hreg.2
    let γ : ℝ →ᴬ[ℝ] Covariate d := ContinuousAffineMap.lineMap x y
    let F : ℝ → ℝ := f ∘ γ
    have hγ : MapsTo γ (Icc (0 : ℝ) 1) (cube d) := fun w hw =>
      (convex_cube d).segment_subset hx hy (lineMap_mem_segment ℝ x y hw)
    have hF : ContDiffOn ℝ (n + 1) F (Icc (0 : ℝ) 1) := hft.comp γ.contDiff.contDiffOn hγ
    have hd := hF.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n : (n : WithTop ℕ∞) < (n + 1 : ℕ))
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
    obtain ⟨z, hz, hrem⟩ := taylor_mean_remainder_lagrange (f := F) (n := n) (x₀ := (0 : ℝ)) (x := 1)
      (by norm_num) (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hF.of_succ)
      (by simpa only [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.mono Ioo_subset_Icc_self)
    have hz' : z ∈ Icc (0 : ℝ) 1 := by
      have hzo : z ∈ Ioo (0 : ℝ) 1 := by simpa only [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hz
      exact ⟨hzo.1.le, hzo.2.le⟩
    have hnormz : ‖γ z - x‖ ≤ ‖y - x‖ := by
      simp only [γ, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module',
        add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hz'.2
    have hD' : ‖iteratedFDerivWithin ℝ (n + 1) f (cube d) (γ z) -
        iteratedFDerivWithin ℝ (n + 1) f (cube d) x‖ ≤
        (d : ℝ) ^ (n + 1) * H * ‖y - x‖ ^ holderExponent t := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [multilinear_coordinate_expansion]
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin (n + 1) → Fin d =>
          (∏ i, ‖v i‖) * (H * ‖y - x‖ ^ holderExponent t)) fun σ _ => ?_).trans_eq (by simp; ring)
      rw [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
      have hmod := holderBall_coordinate_modulus f t H hH hf (hk.symm ▸ σ) (γ z) x (hγ hz') hx
      have hmod' : |coordinateDerivative f (n + 1) σ (γ z) - coordinateDerivative f (n + 1) σ x| ≤
          H * ‖y - x‖ ^ holderExponent t := by
        refine (le_of_eq_of_le (by generalize holderOrder t = q at hk hmod; subst hk; rfl) hmod).trans ?_
        gcongr; exact (holderExponent_pos hreg.1).le
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v i) (σ i))
        (by simpa [coordinateDerivative] using hmod') (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hDD : |iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z -
        iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) 0| ≤
        (d : ℝ) ^ (n + 1) * H * ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) := by
      rw [linePath_iteratedDerivWithin f hft le_rfl x y hx hy z hz',
        linePath_iteratedDerivWithin f hft le_rfl x y hx hy 0 (by simp),
        show γ 0 = x by simp [γ, ContinuousAffineMap.coe_lineMap_eq], ← Real.norm_eq_abs]
      have hb := (iteratedFDerivWithin ℝ (n + 1) f (cube d) (γ z) -
        iteratedFDerivWithin ℝ (n + 1) f (cube d) x).le_opNorm fun _ => y - x
      simp only [ContinuousMultilinearMap.sub_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hD' (by positivity))
    have hTaylor : taylorWithinEval F (n + 1) (Icc (0 : ℝ) 1) 0 1 =
        MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (n + 1) x) := by
      rw [taylor_within_apply, holderTaylorPolynomial_eval]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [linePath_iteratedDerivWithin f hft (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
        x y hx hy 0 (by simp), show γ 0 = x by simp [γ, ContinuousAffineMap.coe_lineMap_eq]]
      simp
    have herror : f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (n + 1) x) =
        (iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z -
          iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) 0) / (n + 1).factorial := by
      rw [← hTaylor, taylorWithinEval_succ]
      simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_pow, mul_one,
        smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hrem ⊢
      have hf1 : F 1 = f y := by simp [F, γ, ContinuousAffineMap.coe_lineMap_eq]
      rw [hf1] at hrem; linear_combination hrem
    rw [herror, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 1).factorial)]
    refine (div_le_div_of_nonneg_right hDD (by positivity)).trans_eq ?_
    have hepow : ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) = ‖y - x‖ ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg _)
        (holderExponent_pos hreg.1).le (by positivity), show holderExponent t + (n + 1 : ℕ) = t by
          simp only [holderExponent, hk]; ring]
    rw [← hepow]; ring

end RoughRegime.Model
