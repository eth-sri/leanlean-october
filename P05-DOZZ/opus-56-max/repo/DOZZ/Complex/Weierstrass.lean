module

public import DOZZ.Complex.Identity
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import DOZZ.Complex.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace DOZZ.Proofs

/-- The product Cauchy kernel without its contour Jacobian. -/
def productCauchyKernel {N : ℕ} (z w : Fin N → ℂ) : ℂ :=
  ∏ i, (w i - z i)⁻¹

variable {N : ℕ} (a : Fin N → ℂ) {f : (Fin N → ℂ) → ℂ} (R : Fin N → ℝ) {w z : Fin N → ℂ}
  (v : Fin N → ℂ) (θ : Fin N → ℝ)

/-- Torus coordinates lie on the specified coordinate circles. -/
theorem torusMap_coordinate_mem_sphere (hR : ∀ i, 0 ≤ R i) (i : Fin N) :
    torusMap a R θ i ∈ Metric.sphere (a i) (R i) :=
  circleMap_mem_sphere _ (hR i) _

/-- The whole product torus lies in the closed coordinate polydisc. -/
theorem torusMap_mem_closed_pi (hR : ∀ i, 0 ≤ R i) :
    torusMap a R θ ∈ Set.pi Set.univ  fun i => Metric.closedBall (a i) (R i)  := fun i _ => Metric.sphere_subset_closedBall (torusMap_coordinate_mem_sphere a R θ hR i)

/-- The product torus parameterization is continuous. -/
theorem continuous_torusMap :
    Continuous (torusMap a R) := by
  unfold torusMap
  fun_prop

/-- An interior coordinate cannot meet its boundary circle. -/
theorem coordinate_sub_ne_zero_on_torus {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R)
    (θ : Fin N → ℝ) (i : Fin N) : torusMap a R θ i - z i ≠ 0 := by
  intro heq
  have hi := torusMap_coordinate_mem_sphere a R θ (fun i => (hR i).le) i
  rw [sub_eq_zero.mp heq, Metric.mem_sphere, dist_eq_norm] at hi
  exact (hz i).ne hi

/-- The product kernel is continuous on the torus for an interior parameter. -/
theorem continuous_productCauchyKernel_torus (hR : ∀ i, 0 < R i) (hz : z ∈ complexPolydisc a R) :
    Continuous  fun θ => productCauchyKernel z (torusMap a R θ)  := by
  apply continuous_finsetProd
  intro i _
  exact (((continuous_apply i).comp (continuous_torusMap a R)).sub continuous_const).inv₀
    (coordinate_sub_ne_zero_on_torus a R hR z hz · i)

/-- A function continuous on the closed polydisc is continuous along its torus. -/
theorem continuous_on_torus (hR : ∀ i, 0 < R i) (hf : ContinuousOn f (Set.pi Set.univ  fun i => Metric.closedBall (a i) (R i) )) :
    Continuous  fun θ => f (torusMap a R θ)  := by
  rw [← continuousOn_univ]
  exact hf.comp (continuous_torusMap a R).continuousOn
    fun θ _ => torusMap_mem_closed_pi a R θ fun i => (hR i).le

/-- The Cauchy integrand is torus integrable. -/
theorem torusIntegrable_productCauchyKernel (hR : ∀ i, 0 < R i) (hf : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)))) (hz : z ∈ complexPolydisc a R) :
    TorusIntegrable (fun w => f w * productCauchyKernel z w) a R := ((continuous_on_torus a R hR hf).mul
                                                                (continuous_productCauchyKernel_torus a R hR hz)).continuousOn.integrableOn_compact
                                                                isCompact_Icc

/-- The initial coordinate and the tail rebuild the full vector. -/
theorem cons_zero_tail (z : Fin (N + 1) → ℂ) :
    Fin.cons (z 0) (z ∘ Fin.succ) = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  rfl

/-- Inserting a fixed initial coordinate is complex differentiable. -/
theorem differentiable_cons_tail (w : ℂ) :
    Differentiable ℂ (Fin.cons (α := fun _ => ℂ) w : (Fin N → ℂ) → (Fin (N + 1) → ℂ)) := by
  fun_prop

/-- Varying just the initial coordinate is complex differentiable. -/
theorem differentiable_cons_head :
    Differentiable ℂ (fun w => Fin.cons (α := fun _ => ℂ) w v) := by
  fun_prop

/-- Closed polydisc membership splits into initial and tail coordinates. -/
theorem mem_closed_pi_cons (a : Fin (N + 1) → ℂ) (R : Fin (N + 1) → ℝ) (w : ℂ) :
    Fin.cons (α := fun _ => ℂ) w v ∈ Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ↔
      w ∈ Metric.closedBall (a 0) (R 0) ∧
      v ∈ Set.pi Set.univ  fun i => Metric.closedBall (a i.succ) (R i.succ)  := by
  constructor
  · tauto
  · rintro ⟨hw, hv⟩ i _
    refine Fin.cases ?_ (fun j => ?_) i
    · assumption
    tauto

/-- Iterated scalar Cauchy gives the exact product contour representation.

The induction uses `torusIntegral_succ`, whose Fubini hypothesis was established
from continuity of the nonsingular kernel on the compact product torus. At
every scalar boundary point the remaining closed polydisc stays in `U`, so
the induction applies even on the product's distinguished boundary.
-/
theorem torusIntegral_productCauchyKernel {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hR : ∀ i, 0 < R i) (hclosed : Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U) (hz : z ∈ complexPolydisc a R) :
    torusIntegral (fun w => f w * productCauchyKernel z w) a R =
      (2 * Real.pi * I : ℂ) ^ N * f z := by
  induction N with
  | zero =>
      simp only [torusIntegral_dim0, productCauchyKernel, Fin.prod_univ_zero,
        mul_one, pow_zero, one_mul]
      congr 1
      exact Subsingleton.elim a z
  | succ N ih =>
      rw [torusIntegral_succ (torusIntegrable_productCauchyKernel a R hR (hf.continuousOn.mono hclosed) hz)]
      have htail : (z ∘ Fin.succ) ∈
          Set.pi Set.univ (fun i => Metric.closedBall (a i.succ) (R i.succ)) := by
        intro i _
        simpa only [Metric.mem_closedBall, dist_eq_norm, Function.comp_apply] using (hz i.succ).le
      have hstep : EqOn
          (fun w => torusIntegral (fun v => f (Fin.cons  w v) * productCauchyKernel z (Fin.cons  w v))
            (a ∘ Fin.succ) (R ∘ Fin.succ))
          (fun w => (2 * Real.pi * I) ^ N * ((w - z 0)⁻¹ * f (Fin.cons  w (z ∘ Fin.succ))))
          (Metric.sphere (a 0) (R 0)) := by
        intro w hw
        dsimp only
        let V := (Fin.cons (α := fun _ => ℂ) w) ⁻¹' U
        have hwclosed := Metric.sphere_subset_closedBall hw
        have hih := ih (a ∘ Fin.succ) (R ∘ Fin.succ) (U := V) (f := f ∘ Fin.cons (α := fun _ => ℂ) w) (hU.preimage (differentiable_cons_tail w).continuous) (hf.comp (differentiable_cons_tail w).differentiableOn fun _ ht => ht)
          (fun i => hR i.succ) (by
            intro v hv
            exact hclosed ((mem_closed_pi_cons v a R w).mpr ⟨hwclosed, hv⟩)) (z := z ∘ Fin.succ) fun i => hz i.succ
        rw [show (fun v => f (Fin.cons (α := fun _ => ℂ) w v) * productCauchyKernel z (Fin.cons (α := fun _ => ℂ) w v)) =
            (fun v => (w - z 0)⁻¹ * (f (Fin.cons (α := fun _ => ℂ) w v) * productCauchyKernel (z ∘ Fin.succ) v)) by
            funext v
            rw [show ∀ (z : Fin (N + 1) → ℂ) (w : ℂ) (v : Fin N → ℂ), productCauchyKernel z (Fin.cons (α := fun _ => ℂ) w v) = (w - z 0)⁻¹ * productCauchyKernel (z ∘ Fin.succ) v by
                intro z w v
                simp only [productCauchyKernel, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
                  Function.comp_apply]]
            ring, torusIntegral_const_mul]
        grind
      rw [circleIntegral.integral_congr (hR 0).le hstep, circleIntegral.integral_const_mul]
      have hheadMap : MapsTo (fun w => Fin.cons  w (z ∘ Fin.succ))
          (Metric.closedBall (a 0) (R 0)) U := fun w hw => hclosed ((mem_closed_pi_cons (z ∘ Fin.succ) a R w).mpr ⟨hw, htail⟩)
      have hc : ContinuousOn (fun w => f (Fin.cons (α := fun _ => ℂ) w (z ∘ Fin.succ)))
          (Metric.closedBall (a 0) (R 0)) :=
        hf.continuousOn.comp (differentiable_cons_head (z ∘ Fin.succ)).continuous.continuousOn hheadMap
      have hd : ∀ w ∈ Metric.ball (a 0) (R 0) \ (∅ : Set ℂ),
          DifferentiableAt ℂ (fun w => f (Fin.cons (α := fun _ => ℂ) w (z ∘ Fin.succ))) w := by
        intro w hw
        exact (hf.differentiableAt (hU.mem_nhds (hheadMap (Metric.ball_subset_closedBall hw.1)))).comp w
          (differentiable_cons_head (z ∘ Fin.succ) w)
      have hscalar := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty (show z 0 ∈ Metric.ball (a 0) (R 0) by
          simpa only [Metric.mem_ball, dist_eq_norm] using hz 0) hc hd
      simp only [smul_eq_mul, cons_zero_tail] at hscalar
      grind

/-- The joint complex derivative of the product Cauchy kernel. -/
def productCauchyKernelDeriv {N : ℕ} (z w : Fin N → ℂ) :
    (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, (w j - z j)⁻¹) •
    (((w i - z i) ^ 2)⁻¹ • ContinuousLinearMap.proj i)

/-- Finite product differentiation supplies the joint kernel derivative. -/
theorem hasFDerivAt_productCauchyKernel (hne : ∀ i, w i - z i ≠ 0) :
    HasFDerivAt (fun v => productCauchyKernel v w) (productCauchyKernelDeriv z w) z := by
  have h := HasFDerivAt.finsetProd (u := Finset.univ)
    fun i _ =>  show HasFDerivAt (fun v : Fin N → ℂ => (w i - v i)⁻¹) (((w i - z i) ^ 2)⁻¹ • (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)) z by
      have h := (hasDerivAt_inv (hne i)).comp_hasFDerivAt z (((ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := z)).const_sub _)
      aesop 
  assumption

/-- Coordinate evaluation has operator norm at most one in the finite maximum norm. -/
theorem norm_coordinate_proj_le_one (i : Fin N) :
    ‖(ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  simpa using norm_le_pi_norm ..

/-- Fixed coordinate bounds give a fixed bound for the joint derivative. -/
def productCauchyDerivBound {N : ℕ} (b : Fin N → ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, b j) * (b i) ^ 2

/-- Componentwise inverse bounds control the operator norm of the full derivative. -/
theorem norm_productCauchyKernelDeriv_le {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i) (hbound : ∀ i, ‖(w i - z i)⁻¹‖ ≤ b i) :
    ‖productCauchyKernelDeriv z w‖ ≤ productCauchyDerivBound b := by
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_prod, norm_smul, norm_inv, norm_pow]
  have hsquare : (‖w i - z i‖ ^ 2)⁻¹ ≤ (b i) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by simp_all) 2
  exact mul_le_mul (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hbound j) ((mul_le_mul_of_nonneg_left (norm_coordinate_proj_le_one i) (by positivity)).trans (by linarith)) (by positivity) (Finset.prod_nonneg fun j _ => hb j)

/-- The half-sized parameter polydisc stays a fixed distance from every contour coordinate. -/
theorem inverse_coordinate_bound_on_torus {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (z : Fin N → ℂ)
    (hz : z ∈ complexPolydisc a  fun i => R i / 2 ) (θ : Fin N → ℝ) (i : Fin N) :
    ‖(torusMap a R θ i - z i)⁻¹‖ ≤ (R i / 2)⁻¹ := by
  have hcircle := torusMap_coordinate_mem_sphere a R θ (fun i => (hR i).le) i
  have hdiff := norm_sub_norm_le (torusMap a R θ i - a i) (z i - a i)
  rw [show ‖torusMap .. - a i‖ = R i by simp_all, show  torusMap .. - a i  - (z i - a i) = torusMap .. - z i by ring] at hdiff
  have hden : R i / 2 ≤ ‖torusMap a R θ i - z i‖ := by linarith [hz i]
  have hhalf := half_pos (hR i)
  rw [norm_inv]
  gcongr

variable (hz : z ∈ complexPolydisc a R)

include hz in
/-- The derivative kernel is continuous in the contour parameter. -/
theorem continuous_productCauchyKernelDeriv_torus (hR : ∀ i, 0 < R i) :
    Continuous  fun θ => productCauchyKernelDeriv z (torusMap a R θ)  := by
  apply continuous_finsetSum
  intro i _
  apply Continuous.fun_smul
  · apply continuous_finsetProd
    intro j _
    exact (((continuous_apply j).comp (continuous_torusMap a R)).sub continuous_const).inv₀
      (coordinate_sub_ne_zero_on_torus a R hR z hz · j)
  · apply Continuous.fun_smul
    · exact ((((continuous_apply i).comp (continuous_torusMap a R)).sub continuous_const).pow 2).inv₀
        fun θ => pow_ne_zero _ (coordinate_sub_ne_zero_on_torus a R hR z hz θ i)
    fun_prop

/-- The finite angle cube used by the torus integral. -/
def angleCube (N : ℕ) : Set (Fin N → ℝ) := Icc 0 (fun _ => 2 * Real.pi)

/-- The restricted angle measure is finite, including in dimension zero. -/
instance angleCube_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (angleCube N)) :=
  ⟨by simpa [angleCube] using (measure_Icc_lt_top (a := (0 : Fin N → ℝ))
    (b := fun _ => 2 * Real.pi))⟩

/-- The Jacobian factor in the torus parametrization. -/
def torusJacobian {N : ℕ} (R : Fin N → ℝ) (θ : Fin N → ℝ) : ℂ :=
  ∏ i, (R i : ℂ) * exp ((θ i : ℂ) * I) * I

/-- The Jacobian is continuous in the angle parameter. -/
theorem continuous_torusJacobian :
    Continuous (torusJacobian R) := by
  unfold torusJacobian
  fun_prop

/-- Its norm is constant on the angle cube. -/
theorem norm_torusJacobian :
    ‖torusJacobian R θ‖ = ∏ i, |R i| := by
  simp [torusJacobian]

/-- The Cauchy transform of a boundary function. -/
def polydiscCauchy {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (z : Fin N → ℂ) : ℂ :=
  torusIntegral (fun w => f w * productCauchyKernel z w) a R

/-- Its candidate joint complex derivative. -/
def polydiscCauchyDeriv {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (z : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∫ θ in angleCube N,
    torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ))

/-- The half-sized polydisc is contained in the original one. -/
theorem half_complexPolydisc_subset (hR : ∀ i, 0 < R i) :
    complexPolydisc a (fun i => R i / 2) ⊆ complexPolydisc a R := fun z hz i => (hz i).trans (half_lt_self (hR i))

include hz in
/-- The derivative contour integrand is continuous. -/
theorem continuous_polydiscCauchyDeriv_integrand (hR : ∀ i, 0 < R i) (hc : ContinuousOn f (Set.pi Set.univ  fun i => Metric.closedBall (a i) (R i) )) :
    Continuous  fun θ => torusJacobian R θ •
       f (torusMap a R θ) • productCauchyKernelDeriv z (torusMap a R θ)   :=
  (continuous_torusJacobian R).fun_smul ((continuous_on_torus a R hR hc).fun_smul
    (continuous_productCauchyKernelDeriv_torus a R hz hR))

/-- A fixed norm estimate transfers uniform convergence to another family of functions. -/
theorem tendstoUniformlyOn_of_norm_bound {X Z E : Type*} [NormedAddCommGroup E] {F : ℕ → X → ℂ} {f : X → ℂ} {G : ℕ → Z → E} {g : Z → E} {S : Set X} {T : Set Z} {C : ℝ} (hC : 0 ≤ C) (hlim : TendstoUniformlyOn F f atTop S) (hbound : ∀ n δ, 0 ≤ δ → (∀ x ∈ S, ‖F n x - f x‖ ≤ δ) →
      ∀ z ∈ T, ‖G n z - g z‖ ≤ C * δ) :
    TendstoUniformlyOn G g atTop T := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε / (C + 1)) (by positivity)] with n hn
  intro z hz
  rw [dist_eq_norm, norm_sub_rev]
  refine (hbound n (ε / (C + 1)) (by positivity)
    (fun x hx => ?_) z hz).trans_lt ?_
  · simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le
  · calc
      _ < (C + 1) * (ε / (C + 1)) := by
        bound
      _ = ε := by field_simp

/-- A normalized Cauchy representation supplies the derivative of the represented function. -/
theorem hasFDerivAt_of_polydiscCauchy_eq {N : ℕ} (f : (Fin N → ℂ) → ℂ)
    (a : Fin N → ℂ) (R : Fin N → ℝ) (hR : ∀ i, 0 < R i)
    (hc : ContinuousOn f (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))))
    (heq : EqOn (polydiscCauchy f a R) (fun v => (2 * Real.pi * I) ^ N * f v)
      (complexPolydisc a (fun i => R i / 2)))
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a (fun i => R i / 2)) :
    HasFDerivAt f (((2 * Real.pi * I) ^ N)⁻¹ • polydiscCauchyDeriv f a R z) z := by
  obtain ⟨M, hM, hb⟩ := (show ∃ M > 0, ∀ θ, ‖f _‖ ≤ M by
      obtain ⟨M, hM, hb⟩ := ((isCompact_closed_pi ..).image_of_continuousOn hc).isBounded.exists_pos_norm_le
      exact ⟨M, hM, fun θ => hb _ (mem_image_of_mem f
        (torusMap_mem_closed_pi a R θ fun i => (hR i).le))⟩)
  apply ((show HasFDerivAt (polydiscCauchy f a R) _ z by
      let b (i : Fin N) := (R i / 2)⁻¹
      let B  := (∏ i, |R i|) * M * productCauchyDerivBound b
      let F (v : Fin N → ℂ) (θ : Fin N → ℝ) := torusJacobian R θ * (f (torusMap a R θ) * productCauchyKernel v (torusMap a R θ))
      let F' (v : Fin N → ℂ) (θ : Fin N → ℝ) := torusJacobian R θ • (f (torusMap a R θ) • productCauchyKernelDeriv v (torusMap a R θ))
      have hfcont := continuous_on_torus (f := f) a R hR hc
      have hF : ∀ v ∈ complexPolydisc a _, Continuous _ := fun v hv => (continuous_torusJacobian R).mul (hfcont.mul
                                                                                      (continuous_productCauchyKernel_torus (z := v) a R hR (half_complexPolydisc_subset a R hR hv)))
      exact ((differentiableOn_integral_polydisc (P := volume.restrict (angleCube N)) (R := fun i => R i / 2) (F := F) (bound := fun _ => B) a (fun i => half_pos (hR i)) F' (fun v hv => (hF v hv).aestronglyMeasurable) (fun v hv => ((fun v hv => (continuous_torusJacobian R).fun_smul (hfcont.fun_smul
                       (continuous_productCauchyKernelDeriv_torus (z := v) a R (half_complexPolydisc_subset a R hR hv) hR))) v hv).aestronglyMeasurable) ((hF a (mem_complexPolydisc_center a fun i => half_pos (hR i))).continuousOn.integrableOn_compact
                                                                                             isCompact_Icc) (integrable_const B) (Eventually.of_forall fun θ v hv => (show ∀ θ v, v ∈ complexPolydisc a _ → ‖F' v θ‖ ≤ B by
          intro θ v hv
          rw [norm_smul, norm_smul, norm_torusJacobian]
          exact LE.le.trans_eq (by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul (hb θ)
                    (norm_productCauchyKernelDeriv_le (z := v) (w := torusMap a R θ) (b := b) (fun i => inv_nonneg.mpr (half_pos (hR i)).le) (inverse_coordinate_bound_on_torus a R hR v hv θ))
                    (norm_nonneg _) hM.le) (mul_assoc ..).symm) θ v hv) (Eventually.of_forall fun θ v hv => (fun θ v hv => ((hasFDerivAt_productCauchyKernel (z := v) (w := torusMap a R θ) (coordinate_sub_ne_zero_on_torus a R hR v (half_complexPolydisc_subset a R hR hv) θ)).const_mul
                                               _).const_mul _) θ v hv)).2 z hz).2.2).const_mul
 _).congr_of_eventuallyEq
  filter_upwards [(isOpen_complexPolydisc  a).mem_nhds hz] with v hv
  aesop

end DOZZ.Proofs
