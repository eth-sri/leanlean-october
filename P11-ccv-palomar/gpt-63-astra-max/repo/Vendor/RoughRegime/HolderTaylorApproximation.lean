module

public import RoughRegime.LowerMeasure

@[expose] public section

noncomputable section

section
/-! Exact Hölder norms of constant functions, using the model's actual coordinate
derivatives. This discharges the smoothness requirement for constant local paths. -/

open MeasureTheory
open scoped ENNReal

namespace RoughRegime.Model

theorem holderExponent_pos {t : ℝ} (ht : 0 < t) : 0 < holderExponent t := by
  unfold holderExponent holderOrder
  simp [*]
  linarith [Nat.ceil_lt_add_one ht.le]

end RoughRegime.Model
end

section
/-! Geometry and derivative uniqueness on the source unit cube. -/

open Set

namespace RoughRegime.Model

section
variable (d : ℕ)

theorem convex_cube : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  constructor
  · exact add_nonneg (mul_nonneg ha hxj.1) (mul_nonneg hb hyj.1)
  · change a * x j + b * y j ≤ 1
    apply LE.le.trans_eq (add_le_add (mul_le_mul_of_nonneg_left hxj.2 ha)
      (mul_le_mul_of_nonneg_left hyj.2 hb))
    nlinarith

theorem uniqueDiffOn_cube : UniqueDiffOn ℝ (cube d) :=
  uniqueDiffOn_convex (convex_cube d) (by
      let c : Covariate d := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
      refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
      apply Filter.mem_of_superset (Metric.ball_mem_nhds c (by norm_num : (0 : ℝ) < 1 / 2))
      intro x hx j
      have hcoord : |x j - 1 / 2| < 1 / 2 := by
        have hb := PiLp.norm_apply_le (x - c) j
        apply hb.trans_lt
        simpa [dist_eq_norm] using hx
      grind)

end

theorem coordinateDerivative_eq_iteratedFDeriv {d : ℕ} {f : Covariate d → ℝ}
    {q : ℕ} {σ : Fin q → Fin d} {x : Covariate d} (hx : x ∈ cube d)
    (hf : ContDiffAt ℝ q f x) :
    coordinateDerivative f σ x =
      iteratedFDeriv ℝ q f x (fun j => EuclideanSpace.single (σ j) 1) := by
  unfold coordinateDerivative
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cube d) hf hx]

end RoughRegime.Model
end

section
/-! A uniform spatial modulus derived from the model's actual Hölder norm. -/

open Set
open scoped ContDiff
namespace RoughRegime.Model

section
variable {d : ℕ} {f : Covariate d → ℝ} {t H : ℝ} (hH : 0 ≤ H) (hf : f ∈ holderBall t H)
include hf

theorem holderBall_regular : 0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) := by
  change holderNorm f t ≤ ENNReal.ofReal H at hf
  unfold holderNorm at hf
  split_ifs at hf with hreg
  · exact hreg
  · exact False.elim (ENNReal.ofReal_ne_top (top_le_iff.mp hf))

include hH

theorem holderBall_coordinate_modulus
    (σ : Fin (holderOrder t) → Fin d)
    {x y : Covariate d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |coordinateDerivative f σ x - coordinateDerivative f σ y| ≤
      H * ‖x - y‖ ^ holderExponent t := by
  by_cases he : x = y
  · subst y
    simpa using mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x - x)) (holderExponent t))
  · have hreg := holderBall_regular hf
    change holderNorm f t ≤ ENNReal.ofReal H at hf
    have hp : ENNReal.ofReal (|coordinateDerivative f σ x -
        coordinateDerivative f σ y| / ‖x - y‖ ^ holderExponent t) ≤
        holderSeminorm f t := le_iSup_of_le σ (le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl)))))
    have hb :=
      (ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans (by
          unfold holderNorm at hf
          rw [ite_eq_left hreg] at hf
          exact le_trans le_add_self hf))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hb

end

theorem coordinateDerivative_of_order_zero {d : ℕ} {f : Covariate d → ℝ}
    {q : ℕ} (hq : q = 0) {σ : Fin q → Fin d} {x : Covariate d} :
    coordinateDerivative f σ x = f x := by
  subst q
  rfl

theorem holderBall_spatial_modulus {d : ℕ} {f : Covariate d → ℝ} (t H : ℝ)
    (hH : 0 ≤ H) (hf : f ∈ holderBall t H) (x y : Covariate d)
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f x - f y| ≤ ((d : ℝ) + 1) * H * ‖x - y‖ ^ min t 1 := by
  have hreg := holderBall_regular hf
  by_cases ht : t ≤ 1
  · have hk : holderOrder t = 0 := by
      have hh : Nat.ceil t ≤ 1 := Nat.ceil_le.mpr (by simpa using ht)
      unfold holderOrder
      omega
    have hb := holderBall_coordinate_modulus hH hf
      (fun i => Fin.elim0 (show Fin 0 from hk ▸ i)) hx hy
    have hzero : ∀ (σ : Fin (holderOrder t) → Fin d) z,
        coordinateDerivative f σ z = f z := fun σ z =>
      coordinateDerivative_of_order_zero hk
    rw [hzero, hzero] at hb
    simp only [holderExponent, hk, min_eq_left ht, sub_zero, Nat.cast_zero] at hb ⊢
    exact hb.trans (mul_le_mul_of_nonneg_right
      (show H ≤ ((d : ℝ) + 1) * H by nlinarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hk : 1 ≤ holderOrder t := by
      have hh : 1 < Nat.ceil t := Nat.lt_ceil.mpr (by simpa using lt_of_not_ge ht)
      unfold holderOrder
      omega
    have hbound : ∀ z ∈ cube d, ‖fderivWithin ℝ f (cube d) z‖ ≤ (d : ℝ) * H := by
      intro z hz
      have linear_norm_le_coordinate_bound
          (L : Covariate d →L[ℝ] ℝ) (hb : ∀ i, |L (EuclideanSpace.single i 1)| ≤ H) : ‖L‖ ≤ (d : ℝ) * H := by
        classical
        apply L.opNorm_le_bound (by positivity)
        intro x
        have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp [Pi.single_apply]
        conv_lhs => rw [hx, map_sum]
        calc
          _ ≤ _ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin d, ‖x‖ * H := by
            apply Finset.sum_le_sum
            intro i _
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
              (by bound) (abs_nonneg _) (norm_nonneg _)
          _ = _ := by simp; ring
      apply linear_norm_le_coordinate_bound
      intro i
      let σ' : Fin 1 → Fin d := fun _ => i
      have hb : |coordinateDerivative f σ' z| ≤ H := by
        have hreg := holderBall_regular hf
        change holderNorm f t ≤ ENNReal.ofReal H at hf
        have hp : ENNReal.ofReal |coordinateDerivative f σ' z| ≤ derivativeSup f (holderOrder t) :=
          le_iSup_of_le 1 (le_iSup_of_le hk (le_iSup_of_le σ'
            (le_iSup_of_le z (le_iSup_of_le hz le_rfl))))
        refine (ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans ?_)
        unfold holderNorm at hf
        rw [ite_eq_left hreg] at hf
        exact le_trans le_self_add hf
      simpa only [coordinateDerivative, iteratedFDerivWithin_one_apply ((uniqueDiffOn_cube d) z hz)] using hb
    have hlip := (convex_cube d).norm_image_sub_le_of_norm_fderivWithin_le
      (hreg.2.differentiableOn (by positivity)) hbound hy hx
    rw [Real.norm_eq_abs] at hlip
    rw [min_eq_right (le_of_not_ge ht), Real.rpow_one]
    exact hlip.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

end RoughRegime.Model
end

section
/-! Ordered coordinate derivatives control genuine multilinear operator norms. -/

namespace RoughRegime.Model

variable {d : ℕ} (f : Covariate d → ℝ) (t : ℝ) {q : ℕ}
  (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ) (H : ℝ) (hH : 0 ≤ H)

theorem multilinear_coordinate_expansion
    (v : Fin q → Covariate d) :
    L v = ∑ σ : Fin q → Fin d, (∏ i, v i (σ i)) *
      L (fun i => EuclideanSpace.single (σ i) (1 : ℝ)) := by
  classical
  have hv : v = fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j (1 : ℝ) := by
    funext i
    classical
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change L.toMultilinearMap (fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j (1 : ℝ)) = _
  rw [L.toMultilinearMap.map_sum]
  simp only [L.toMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

include hH

theorem multilinear_norm_le_coordinate_bound
    (hb : ∀ σ : Fin q → Fin d, |L (fun i => EuclideanSpace.single (σ i) 1)| ≤ H) :
    ‖L‖ ≤ (d : ℝ) ^ q * H := by
  classical
  apply L.opNorm_le_bound (by positivity)
  intro v
  rw [multilinear_coordinate_expansion]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin q → Fin d, (∏ i, ‖v i‖) * H := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
      apply mul_le_mul _ (hb σ) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i _ => by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v i) (σ i))
    _ = _ := by simp; ring

end RoughRegime.Model
end

section
/-! Concrete multivariate Taylor polynomials in the original covariates. -/

open MvPolynomial

namespace RoughRegime.Model

variable {d : ℕ} (f : Covariate d → ℝ) (k : ℕ) {q : ℕ}
  (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ) (x y : Covariate d)

def multilinearPolynomial : MvPolynomial (Fin d) ℝ :=
  ∑ σ : Fin q → Fin d, C (L (fun i => EuclideanSpace.single (σ i) 1)) *
    ∏ i, (X (σ i) - C (x (σ i)))

theorem multilinearPolynomial_eval :
    MvPolynomial.eval (fun i => y i) (multilinearPolynomial L x) = L (fun _ => y - x) := by
  classical
  simp only [multilinearPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    map_prod, map_sub, MvPolynomial.eval_X]
  rw [multilinear_coordinate_expansion]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [PiLp.sub_apply]
  ring

theorem multilinearPolynomial_degree : (multilinearPolynomial L x).totalDegree ≤ q := by
  classical
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  trans ∑ _i : Fin q, 1
  · apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_sub_C_le _ _).trans (by rw [totalDegree_X])
  simp

def holderTaylorPolynomial : MvPolynomial (Fin d) ℝ :=
  ∑ q ∈ Finset.range (k + 1), C ((q.factorial : ℝ)⁻¹) *
    multilinearPolynomial (iteratedFDerivWithin ℝ q f (cube d) x) x

theorem holderTaylorPolynomial_degree : (holderTaylorPolynomial f k x).totalDegree ≤ k := by
  classical
  apply totalDegree_finsetSum_le
  intro q hq
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (multilinearPolynomial_degree _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hq))

theorem holderTaylorPolynomial_eval :
    MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f k x) =
      ∑ q ∈ Finset.range (k + 1), (q.factorial : ℝ)⁻¹ *
        iteratedFDerivWithin ℝ q f (cube d) x (fun _ => y - x) := by
  simp [holderTaylorPolynomial, multilinearPolynomial_eval]

end RoughRegime.Model
end

section
/-! Exact within derivatives and Taylor polynomials along cube segments. -/

open Set
open scoped ContDiff
namespace RoughRegime.Model

def linePath {d : ℕ} (x y : Covariate d) : ℝ →ᴬ[ℝ] Covariate d :=
  ContinuousAffineMap.lineMap x y

theorem linePath_mem_cube {d : ℕ} {x y : Covariate d} (hx : x ∈ cube d)
    (hy : y ∈ cube d) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : linePath x y z ∈ cube d := (convex_cube d).segment_subset hx hy (lineMap_mem_segment ℝ x y hz)

@[simp] theorem linePath_zero {d : ℕ} (x y : Covariate d) : linePath x y 0 = x := by
  simp [linePath, ContinuousAffineMap.coe_lineMap_eq]

@[simp] theorem linePath_one {d : ℕ} (x y : Covariate d) : linePath x y 1 = y := by
  simp [linePath, ContinuousAffineMap.coe_lineMap_eq]

@[simp] theorem linePath_contLinear_one {d : ℕ} (x y : Covariate d) :
    (linePath x y).contLinear 1 = y - x := by
  simp [linePath, ContinuousAffineMap.coe_contLinear, AffineMap.lineMap_linear]

variable {d k q : ℕ} {f : Covariate d → ℝ} (hf : ContDiffOn ℝ k f (cube d)) (hq : q ≤ k)
  {x y : Covariate d} (hx : x ∈ cube d) (hy : y ∈ cube d)
include hf hq hx hy

theorem linePath_iteratedDerivWithin
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin q (f ∘ linePath x y) (Icc (0 : ℝ) 1) z =
      iteratedFDerivWithin ℝ q f (cube d) (linePath x y z) (fun _ => y - x) := by
  have he := (((hf.ftaylorSeriesWithin (uniqueDiffOn_cube d)).comp_continuousAffineMap
      (linePath x y)).mono (fun z hz => linePath_mem_cube hx hy
        hz)).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := q)
    (by exact_mod_cast hq) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) hz
  simpa only [iteratedDerivWithin, ftaylorSeriesWithin,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, linePath_contLinear_one] using congrArg (fun L => L (fun _ : Fin q => (1 : ℝ))) he.symm

omit hq

theorem linePath_taylor_eq :
    taylorWithinEval (f ∘ linePath x y) k (Icc (0 : ℝ) 1) 0 1 =
      MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f k x) := by
  rw [taylor_within_apply, holderTaylorPolynomial_eval]
  apply Finset.sum_congr rfl
  intro q hq
  rw [linePath_iteratedDerivWithin hf (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hx hy (by simp), linePath_zero]
  simp

end RoughRegime.Model
end

section
/-! The source Hölder hypothesis gives a genuine Taylor approximation error. -/

open Set
open scoped ContDiff
namespace RoughRegime.Model

@[simp] theorem holderTaylorPolynomial_zero_eval {d : ℕ} (f : Covariate d → ℝ)
    (x y : Covariate d) : MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f 0 x) = f x := by
  simp [holderTaylorPolynomial, multilinearPolynomial_eval, iteratedFDerivWithin_zero_apply]

theorem holderTaylorPolynomial_error {d : ℕ} {f : Covariate d → ℝ}
    (t H : ℝ) (hH : 0 ≤ H) (hf : f ∈ holderBall t H)
    (x y : Covariate d) (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (holderOrder t) x)| ≤
      ((d : ℝ) ^ holderOrder t * H / (holderOrder t).factorial) * ‖y - x‖ ^ t := by
  have hreg := holderBall_regular hf
  cases hk : holderOrder t with
  | zero =>
    rw [holderTaylorPolynomial_zero_eval]
    have hh := holderBall_coordinate_modulus hH hf
      (fun i => Fin.elim0 (show Fin 0 from hk ▸ i)) hy hx
    rw [coordinateDerivative_of_order_zero hk, coordinateDerivative_of_order_zero hk] at hh
    simpa [hk, holderExponent] using hh
  | succ n =>
    have hft : ContDiffOn ℝ (n + 1) f (cube d) := by simpa [hk] using hreg.2
    let F := f ∘ linePath x y
    have hF := hft.comp (linePath x y).contDiff.contDiffOn (fun z hz => linePath_mem_cube hx hy hz)
    have hd := hF.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
    obtain ⟨z, hz, hrem⟩ := taylor_mean_remainder_lagrange (f := F) (n := n)
      (x₀ := (0 : ℝ)) (x := (1 : ℝ)) (by norm_num)
      (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hF.of_succ)
      (by simpa only [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1),
        uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.mono Ioo_subset_Icc_self)
    have hz' : z ∈ Icc (0 : ℝ) 1 := by
      have hzo : z ∈ Ioo (0 : ℝ) 1 := by
        simpa only [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hz
      exact ⟨hzo.1.le, hzo.2.le⟩
    have hD :
        ‖iteratedFDerivWithin ℝ (holderOrder t) f (cube d) (linePath x y z) -
          iteratedFDerivWithin ℝ (holderOrder t) f (cube d) x‖ ≤
          (d : ℝ) ^ holderOrder t * H * ‖(linePath x y z) - x‖ ^ holderExponent t := by
      let x' := linePath x y z
      have hbound := multilinear_norm_le_coordinate_bound
        (iteratedFDerivWithin ℝ (holderOrder t) f (cube d) x' -
          iteratedFDerivWithin ℝ (holderOrder t) f (cube d) x)
        (H * ‖x' - x‖ ^ holderExponent t) (by positivity) (fun σ => by
          simpa only [sub_apply, coordinateDerivative] using
            holderBall_coordinate_modulus hH hf σ (linePath_mem_cube hx hy hz') hx)
      linarith
    rw [hk] at hD
    have hDD : |iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z -
        iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) 0| ≤
        (d : ℝ) ^ (n + 1) * H * ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) := by
      rw [linePath_iteratedDerivWithin hft le_rfl hx hy hz',
        linePath_iteratedDerivWithin hft le_rfl hx hy (by constructor <;> norm_num),
        linePath_zero, ← Real.norm_eq_abs]
      have hb' : ‖iteratedFDerivWithin ℝ (n + 1) f (cube d) (linePath x y z) (fun _ => y - x) -
          iteratedFDerivWithin ℝ (n + 1) f (cube d) x (fun _ => y - x)‖ ≤
          ‖iteratedFDerivWithin ℝ (n + 1) f (cube d) (linePath x y z) -
            iteratedFDerivWithin ℝ (n + 1) f (cube d) x‖ * ‖y - x‖ ^ (n + 1) := by
        simpa only [sub_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (iteratedFDerivWithin ℝ (n + 1) f (cube d) (linePath x y z) -
            iteratedFDerivWithin ℝ (n + 1) f (cube d) x).le_opNorm (fun _ => y - x)
      refine hb'.trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      apply hD.trans
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (by
            simp only [linePath, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module',
              add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz'.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hz'.2)
          (holderExponent_pos hreg.1).le) (by positivity)
    have herror : f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (n + 1) x) =
        (iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z -
          iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) 0) / (n + 1).factorial := by
      rw [← linePath_taylor_eq hft hx hy, taylorWithinEval_succ]
      have hr : F 1 - taylorWithinEval F n (Icc (0 : ℝ) 1) 0 1 =
          iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z / (n + 1).factorial := by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), sub_zero, one_pow, mul_one] using hrem
      have hf1 : F 1 = f y := by simp [F]
      rw [hf1] at hr
      simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
      rw [Nat.factorial_succ]
      push_cast
      dsimp [F] at hr ⊢
      rw [Nat.factorial_succ] at hr
      push_cast at hr
      linear_combination hr
    rw [herror, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 1).factorial)]
    apply (div_le_div_of_nonneg_right hDD (by positivity)).trans_eq
    have he : holderExponent t + (n + 1 : ℕ) = t := by
      simp only [holderExponent, hk]
      ring
    have hepow : ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) = ‖y - x‖ ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg _)
        (holderExponent_pos hreg.1).le (by positivity), he]
    grind

end RoughRegime.Model
end
