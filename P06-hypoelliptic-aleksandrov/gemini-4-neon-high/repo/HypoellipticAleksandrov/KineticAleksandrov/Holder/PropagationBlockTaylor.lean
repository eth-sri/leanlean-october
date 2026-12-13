module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.CovarianceBoundsTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierFinite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.ProjIcc
import PDEFoundation.Ambient.HilbertVec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real
open Set MeasureTheory Filter
open scoped Topology

section
variable {d : ℕ}

/-- Differentiating a negative exponential gives its native classical gradient. -/
theorem classicalGradient_exp_neg {g : Vec d → ℝ} {W : Vec d}
    (hg : DifferentiableAt ℝ g W) :
    classicalGradient (fun V => exp (-g V)) W =
      (-exp (-g W)) • classicalGradient g W := by
  ext i
  unfold classicalGradient
  have he := (hg.hasFDerivAt.neg.exp).fderiv
  simp at he
  rw [he]
  simp [smul_eq_mul]

/-- The exponential Hessian includes both the gradient square and the quadratic Hessian. -/
theorem sliceHessian_exp_neg {g : Vec d → ℝ}
    (hg : ContDiff ℝ 2 g) (W : Vec d) (i j : Fin d) :
    sliceHessian (fun V => exp (-g V)) W i j = exp (-g W) *
      (classicalGradient g W i * classicalGradient g W j - sliceHessian g W i j) := by
  have hgrad : (fun V => classicalGradient (fun U => exp (-g U)) V) =
      (fun V => (-exp (-g V)) • classicalGradient g V) := by
    funext V
    exact classicalGradient_exp_neg (hg.differentiable (by norm_num) V)
  have hd := hg.differentiable (by norm_num) W
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) W :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) W
  have hgj : HasFDerivAt (fun V => classicalGradient g V j)
      (fderiv ℝ (fun V => classicalGradient g V j) W) W :=
    (hfd.clm_apply (differentiableAt_const (basisVec j))).hasFDerivAt
  have hp := (hd.hasFDerivAt.neg.exp.neg).mul hgj
  have heq : (fun V => ((-exp (-g V)) • classicalGradient g V) j) =
      (fun V => (-exp (-g V)) * classicalGradient g V j) := by
    funext V
    rfl
  unfold sliceHessian
  rw [hgrad]
  have hgjval : fderiv ℝ (fun V => classicalGradient g V j) W (basisVec i) =
      (fderiv ℝ (fun V => classicalGradient g V) W (basisVec i)) j := by
    exact (congrArg (fun L => L (basisVec i))
      ((hasFDerivAt_apply (𝕜 := ℝ) j (classicalGradient g W)).comp W
        (show DifferentiableAt ℝ (classicalGradient g) W from by
          unfold classicalGradient
          exact differentiableAt_pi.mpr (fun k =>
            hfd.clm_apply (differentiableAt_const (basisVec k)))).hasFDerivAt).fderiv)
  have hG : DifferentiableAt ℝ (fun V => (-exp (-g V)) • classicalGradient g V) W :=
    (hd.neg.exp.neg).smul (differentiableAt_pi.mpr (fun k =>
      hfd.clm_apply (differentiableAt_const (basisVec k))))
  have hcomp := (hasFDerivAt_apply (𝕜 := ℝ) j
    ((-exp (-g W)) • classicalGradient g W)).comp W hG.hasFDerivAt
  have hproj : (fderiv ℝ (fun V => (-exp (-g V)) • classicalGradient g V) W
      (basisVec i)) j =
      fderiv ℝ (fun V => ((-exp (-g V)) • classicalGradient g V) j) W
        (basisVec i) := by
    have hder := hcomp.fderiv
    simp only [Function.comp_def] at hder
    rw [hder]
    rfl
  have hpder := hp.fderiv
  change fderiv ℝ (fun V => -exp (-g V) * classicalGradient g V j) W = _
    at hpder
  simp only [Pi.neg_apply] at hpder
  rw [hproj, heq, hpder]
  simp only [add_apply, smul_apply,
    neg_apply, smul_eq_mul]
  rw [hgjval]
  simp only [classicalGradient]
  ring

/-- Position and velocity compatibility with Euclidean acceleration bound on a closed interval. -/
def IsSkeleton (x v : ℝ → Vec d) (H a b : ℝ) : Prop :=
  ContinuousOn v (Icc a b) ∧
  (∀ s ∈ Icc a b, HasDerivWithinAt x (v s) (Icc a b) s) ∧
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    vecEuclideanNorm (v s - v t) ≤ H * |s - t|)

/-- A closed position–velocity corridor around a compatible path. -/
def corridor (tminus a b kx kv : ℝ) (x v : ℝ → Vec d) :
    Set (KineticPoint d) :=
  {P | P.time - tminus ∈ Icc a b ∧
    vecEuclideanNorm (P.position - x (P.time - tminus)) ≤ kx ∧
    vecEuclideanNorm (P.velocity - v (P.time - tminus)) ≤ kv}

/-- A skeleton's position is continuous on its defining interval. -/
theorem IsSkeleton.continuousOn_position {x v : ℝ → Vec d}
    {H a b : ℝ} (hx : IsSkeleton x v H a b) : ContinuousOn x (Icc a b) :=
  fun s hs => (hx.2.1 s hs).continuousWithinAt

/-- Endpoint-constant extension of the velocity of a skeleton. -/
def extendVelocity (v : ℝ → Vec d) (a b : ℝ) (hab : a ≤ b) :
    ℝ → Vec d := fun s => v (projIcc a b hab s)

/-- The extension agrees with the original velocity on the closed interval. -/
theorem extendVelocity_eq (v : ℝ → Vec d) {a b : ℝ}
    (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a b) :
    extendVelocity v a b hab s = v s := by
  simp only [extendVelocity, projIcc_of_mem hab hs]

/-- Extending velocity by endpoint constants preserves continuity. -/
theorem continuous_extendVelocity {v : ℝ → Vec d} {a b : ℝ}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) :
    Continuous (extendVelocity v a b hab) :=
  hv.domRestrict.comp continuous_projIcc

/-- Extending velocity by endpoint constants preserves the Euclidean Lipschitz constant. -/
theorem extendVelocity_lipschitz {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hH : 0 ≤ H) (hx : IsSkeleton x v H a b) (s t : ℝ) :
    vecEuclideanNorm
      (extendVelocity v a b hab s - extendVelocity v a b hab t) ≤ H * |s - t| := by
  have hdist := (LipschitzWith.projIcc hab).dist_le_mul s t
  have hproj : |(projIcc a b hab s : ℝ) - (projIcc a b hab t : ℝ)| ≤ |s - t| := by
    simpa only [Subtype.dist_eq, dist_eq, NNReal.coe_one, one_mul] using hdist
  exact (hx.2.2 _ (projIcc a b hab s).property _ (projIcc a b hab t).property).trans
    (mul_le_mul_of_nonneg_left hproj hH)

/-- Euclidean interval integral estimate, transported through the existing Hilbert carrier. -/
theorem vecEuclideanNorm_intervalIntegral_le {f : ℝ → Vec d}
    {a b C : ℝ} (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ t ∈ uIoc a b, vecEuclideanNorm (f t) ≤ C) :
    vecEuclideanNorm (∫ t in a..b, f t) ≤ C * |b - a| := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he := e.toContinuousLinearMap.intervalIntegral_comp_comm hf
  rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  change ‖e (∫ t in a..b, f t)‖ ≤ C * |b - a|
  change (∫ t in a..b, e (f t)) = e (∫ t in a..b, f t) at he
  rw [← he]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
    change ‖(f t).toHilbertVec‖ ≤ C
    rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact hbound t ht

/-- The position of a skeleton is the integral of its compatible velocity. -/
theorem IsSkeleton.position_eq_integral {x v : ℝ → Vec d}
    {H a b : ℝ} (hx : IsSkeleton x v H a b) {s : ℝ} (hs : s ∈ Icc a b) :
    x s = x a + ∫ t in a..s, v t := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hint : IntervalIntegrable v volume a s := (hx.1.mono hsub).intervalIntegrable_of_Icc hs.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hx.continuousOn_position.mono hsub) (fun t ht =>
      (hx.2.1 t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))) hint
  rw [hftc]
  abel

/-- Integrating the endpoint-constant velocity gives the tangent extension of position. -/
def extendPosition (x v : ℝ → Vec d) (a b : ℝ) (hab : a ≤ b) :
    ℝ → Vec d := fun s => x a + ∫ t in a..s, extendVelocity v a b hab t

/-- The tangent extension agrees with the original position throughout its interval. -/
theorem extendPosition_eq {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hx : IsSkeleton x v H a b) {s : ℝ} (hs : s ∈ Icc a b) :
    extendPosition x v a b hab s = x s := by
  rw [hx.position_eq_integral hs]
  unfold extendPosition
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact extendVelocity_eq v hab
    ⟨(mem_Icc.mp ((uIcc_of_le hs.1) ▸ ht)).1,
      (mem_Icc.mp ((uIcc_of_le hs.1) ▸ ht)).2.trans hs.2⟩

/-- The tangent extension is compatible with the endpoint-constant velocity globally. -/
theorem hasDerivAt_extendPosition {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hx : IsSkeleton x v H a b) (s : ℝ) :
    HasDerivAt (extendPosition x v a b hab) (extendVelocity v a b hab s) s := by
  have hc := continuous_extendVelocity hab hx.1
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (x a)

/-- Before the initial time, the extension is exactly the initial tangent line. -/
theorem extendPosition_left (x v : ℝ → Vec d) {a b s : ℝ}
    (hab : a ≤ b) (hs : s ≤ a) :
    extendPosition x v a b hab s = x a + (s - a) • v a := by
  unfold extendPosition
  congr 1
  calc
    _ = ∫ _ in a..s, v a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_comm, uIcc_of_le hs] at ht
      simp only [extendVelocity, projIcc_of_le_left hab ht.2]
    _ = _ := intervalIntegral.integral_const _

/-- The compatible tangent extension retains the original acceleration bound on any interval. -/
theorem extendPosition_isSkeleton {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hH : 0 ≤ H) (hx : IsSkeleton x v H a b) (c e : ℝ) :
    IsSkeleton (extendPosition x v a b hab) (extendVelocity v a b hab) H c e :=
  ⟨(continuous_extendVelocity hab hx.1).continuousOn,
    fun s _ => (hasDerivAt_extendPosition hab hx s).hasDerivWithinAt,
    fun s _ t _ => extendVelocity_lipschitz hab hH hx s t⟩

/-- Smooth approximation preserves the acceleration bound and position–velocity compatibility. -/
theorem smooth_skeleton_approx (x v : ℝ → Vec d)
    (H a b : ℝ) (hab : a < b) (hH : 0 ≤ H)
    (hx : IsSkeleton x v H a b) (eps : ℝ) (heps : 0 < eps) :
    ∃ y w : ℝ → Vec d,
      ContDiff ℝ (⊤ : ℕ∞) y ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ s, HasDerivAt y (w s) s) ∧
      (∀ s t, vecEuclideanNorm (w s - w t) ≤ H * |s - t|) ∧
      (∀ s ∈ Icc a b, vecEuclideanNorm (y s - x s) < eps ∧
        vecEuclideanNorm (w s - v s) < eps) := by
  let delta := eps / (2 * (b - a + 1))
  have hden : 0 < 2 * (b - a + 1) := by linarith
  have hd := div_pos heps hden
  obtain ⟨w, hw, hwLip, hwclose⟩ := exists_smooth_lipschitz_approx
    (continuous_extendVelocity hab.le hx.1) hH
    (extendVelocity_lipschitz hab.le hH hx) hd
  let y : ℝ → Vec d := fun s => x a + ∫ t in a..s, w t
  have hy : ∀ s, HasDerivAt y (w s) s := by
    intro s
    exact (intervalIntegral.integral_hasDerivAt_right
      (hw.continuous.intervalIntegrable a s)
      hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuous.continuousAt).const_add (x a)
  have hyderiv := funext fun s => (hy s).deriv
  have hysmooth : ContDiff ℝ (⊤ : ℕ∞) y := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun s => (hy s).differentiableAt, hyderiv.symm ▸ hw⟩
  refine ⟨y, w, hysmooth, hw, hy, hwLip, ?_⟩
  intro s hs
  have hvclose : ∀ t ∈ Icc a b, vecEuclideanNorm (w t - v t) ≤ delta := by
    intro t ht
    simpa only [extendVelocity_eq v hab.le ht] using hwclose t
  have hdelta : delta < eps := by
    dsimp [delta]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hposclose : vecEuclideanNorm (y s - x s) ≤ delta * (s - a) := by
    have hiv : IntervalIntegrable v volume a s :=
      (hx.1.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have heq : y s - x s = ∫ t in a..s, w t - v t := by
      rw [hx.position_eq_integral hs]
      dsimp [y]
      rw [intervalIntegral.integral_sub (hw.continuous.intervalIntegrable a s) hiv]
      abel
    rw [heq]
    have hi := (hw.continuous.intervalIntegrable a s).sub hiv
    have hle := vecEuclideanNorm_intervalIntegral_le hi (fun t ht =>
      hvclose t ⟨(mem_Ioc.mp ((uIoc_of_le hs.1) ▸ ht)).1.le,
        (mem_Ioc.mp ((uIoc_of_le hs.1) ▸ ht)).2.trans hs.2⟩)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hle
  refine ⟨hposclose.trans_lt ?_, (hvclose s hs).trans_lt hdelta⟩
  have hdeq : delta * (2 * (b - a + 1)) = eps := by
    dsimp [delta]
    exact div_mul_cancel₀ eps hden.ne'
  have hsb := hs.2
  nlinarith

/-- A smooth Euclidean Lipschitz velocity has the same Euclidean acceleration bound. -/
theorem vecEuclideanNorm_deriv_le {v : ℝ → Vec d} {H : ℝ}
    (hH : 0 ≤ H) (hv : Differentiable ℝ v)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (s : ℝ) :
    vecEuclideanNorm (deriv v s) ≤ H := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he : HasDerivAt (fun t => e (v t)) (e (deriv v s)) s :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hv s).hasDerivAt
  have hb : ∀ᶠ t in 𝓝 s, ‖e (v t) - e (v s)‖ ≤ H * ‖t - s‖ := by
    exact Eventually.of_forall fun t => by
      rw [← map_sub, norm_eq_abs]
      change ‖(v t - v s).toHilbertVec‖ ≤ H * |t - s|
      rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      exact hLip t s
  have hnorm := norm_deriv_le_of_lip' hH hb
  rw [he.deriv] at hnorm
  rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact hnorm

/-- Young's inequality with exactly the source coefficient `3 lam / 2`. -/
theorem acceleration_young {lam H : ℝ} (hlam : 0 < lam)
    (a p : Vec d) (ha : vecEuclideanNorm a ≤ H) :
    2 * vecDot a p ≤ (3 * lam / 2) * vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
  have hdot := (le_abs_self (vecDot a p)).trans
    ((abs_vecDot_le_vecEuclideanNorm_mul a p).trans
      (mul_le_mul_of_nonneg_right ha (vecEuclideanNorm_nonneg p)))
  have hr := vecEuclideanNorm_sq p
  have hden : 0 < 3 * lam := by positivity
  have hy : 2 * H * vecEuclideanNorm p ≤
      (3 * lam / 2) * vecNormSq p + 2 * H ^ 2 / (3 * lam) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    have hcancel : (3 * lam) * (2 * H ^ 2 / (3 * lam)) = 2 * H ^ 2 := by
      field_simp
    rw [mul_add, hcancel, ← hr]
    nlinarith only [sq_nonneg (3 * lam * vecEuclideanNorm p - 2 * H)]
  exact (mul_le_mul_of_nonneg_left hdot (by norm_num)).trans (by
    simpa only [mul_assoc] using hy)

/-- The source's literal cubic Hermite position polynomial. -/
def hermitePosition (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) : Vec d :=
  let z := s / T
  (2 * z ^ 3 - 3 * z ^ 2 + 1) • x0 + ((z ^ 3 - 2 * z ^ 2 + z) * T) • v0 +
    (-2 * z ^ 3 + 3 * z ^ 2) • x1 + ((z ^ 3 - z ^ 2) * T) • v1

/-- Velocity in displacement-difference coordinates. -/
def hermiteVelocity (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) : Vec d :=
  let z := s / T
  v0 + ((6 * z - 6 * z ^ 2) / T) • (x1 - x0 - T • v0) +
    (3 * z ^ 2 - 2 * z) • (v1 - v0)

/-- Acceleration in displacement-difference coordinates. -/
def hermiteAcceleration (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    Vec d :=
  let z := s / T
  ((6 - 12 * z) / T ^ 2) • (x1 - x0 - T • v0) +
    ((6 * z - 2) / T) • (v1 - v0)

/-- Equivalent displacement representation of the literal polynomial. -/
theorem hermitePosition_eq {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    hermitePosition T x0 v0 x1 v1 s =
      x0 + s • v0 + (3 * (s / T) ^ 2 - 2 * (s / T) ^ 3) •
        (x1 - x0 - T • v0) + (T * ((s / T) ^ 3 - (s / T) ^ 2)) • (v1 - v0) := by
  ext i
  simp only [hermitePosition, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hT]
  ring

/-- Position takes the prescribed initial endpoint. -/
theorem hermitePosition_zero (T : ℝ) (x0 v0 x1 v1 : Vec d) :
    hermitePosition T x0 v0 x1 v1 0 = x0 := by
  simp [hermitePosition]

/-- Position takes the prescribed terminal endpoint. -/
theorem hermitePosition_end {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) : hermitePosition T x0 v0 x1 v1 T = x1 := by
  norm_num [hermitePosition, hT]

/-- Velocity takes the prescribed initial endpoint. -/
theorem hermiteVelocity_zero (T : ℝ) (x0 v0 x1 v1 : Vec d) :
    hermiteVelocity T x0 v0 x1 v1 0 = v0 := by
  simp [hermiteVelocity]

/-- Velocity takes the prescribed terminal endpoint. -/
theorem hermiteVelocity_end {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) : hermiteVelocity T x0 v0 x1 v1 T = v1 := by
  norm_num [hermiteVelocity, hT]

/-- The Hermite velocity polynomial is smooth. -/
theorem contDiff_hermiteVelocity (T : ℝ) (x0 v0 x1 v1 : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (hermiteVelocity T x0 v0 x1 v1) := by
  unfold hermiteVelocity
  fun_prop

/-- The Hermite velocity is the derivative of position. -/
theorem hasDerivAt_hermitePosition {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    HasDerivAt (hermitePosition T x0 v0 x1 v1)
      (hermiteVelocity T x0 v0 x1 v1 s) s := by
  have hz := (hasDerivAt_id s).div_const T
  have hpoly := ((hasDerivAt_const s x0).add ((hasDerivAt_id s).smul_const v0)).add
    ((((hz.pow 2).const_mul 3).sub ((hz.pow 3).const_mul 2)).smul_const
      (x1 - x0 - T • v0))
  have hp := hpoly.add ((((hz.pow 3).sub (hz.pow 2)).const_mul T).smul_const (v1 - v0))
  convert hp using 1
  · funext t
    exact hermitePosition_eq hT x0 v0 x1 v1 t
  · ext i
    simp only [hermiteVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hT]
    ring

/-- The displayed acceleration is the derivative of Hermite velocity. -/
theorem hasDerivAt_hermiteVelocity {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    HasDerivAt (hermiteVelocity T x0 v0 x1 v1)
      (hermiteAcceleration T x0 v0 x1 v1 s) s := by
  have hz := (hasDerivAt_id s).div_const T
  have hp := ((hasDerivAt_const s v0).add
    ((((hz.const_mul 6).sub ((hz.pow 2).const_mul 6)).div_const T).smul_const
      (x1 - x0 - T • v0))).add
    ((((hz.pow 2).const_mul 3).sub (hz.const_mul 2)).smul_const (v1 - v0))
  convert hp using 1
  · funext t
    rfl
  · ext i
    simp only [hermiteAcceleration, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hT]
    ring

/-- Source acceleration bound, with Euclidean norms and no dimension-dependent loss. -/
theorem hermiteAcceleration_bound {T : ℝ} (hT : 0 < T)
    (x0 v0 x1 v1 : Vec d) {s : ℝ} (hs : s ∈ Icc 0 T) :
    vecEuclideanNorm (hermiteAcceleration T x0 v0 x1 v1 s) ≤
      6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
      4 * vecEuclideanNorm (v1 - v0) / T := by
  have hz0 := div_nonneg hs.1 hT.le
  have hz1 := (div_le_one hT).mpr hs.2
  have h6 : |6 - 12 * (s / T)| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |6 * (s / T) - 2| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold hermiteAcceleration
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_div, abs_div,
    abs_of_pos (sq_pos_of_pos hT), abs_of_pos hT]
  have hx := vecEuclideanNorm_nonneg (x1 - x0 - T • v0)
  have hv := vecEuclideanNorm_nonneg (v1 - v0)
  calc
    _ ≤ (6 / T ^ 2) * vecEuclideanNorm (x1 - x0 - T • v0) +
        (4 / T) * vecEuclideanNorm (v1 - v0) :=
      add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h6 (sq_nonneg T)) hx)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 hT.le) hv)
    _ = _ := by ring

/-- A continuous derivative bounded in Euclidean norm bounds increments with the same constant. -/
theorem euclidean_lipschitz_of_derivative {v acc : ℝ → Vec d}
    {a b H : ℝ} (ha : Continuous acc)
    (hder : ∀ s, HasDerivAt v (acc s) s)
    (hbound : ∀ s ∈ Icc a b, vecEuclideanNorm (acc s) ≤ H) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      vecEuclideanNorm (v s - v t) ≤ H * |s - t| := by
  have hkey : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      vecEuclideanNorm (v t - v s) ≤ H * |t - s| := by
    intro s hs t ht hst
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hder u) (ha.intervalIntegrable s t)]
    apply vecEuclideanNorm_intervalIntegral_le (ha.intervalIntegrable s t)
    intro u hu
    rw [uIoc_of_le hst] at hu
    exact hbound u ⟨hs.1.trans hu.1.le, hu.2.trans ht.2⟩
  intro s hs t ht
  rcases le_total t s with hts | hst
  · exact hkey t ht s hs hts
  · rw [vecEuclideanNorm_sub_comm, abs_sub_comm]
    exact hkey s hs t ht hst

/-- The cubic Hermite path is an admissible skeleton with the source acceleration constant. -/
theorem hermite_isSkeleton {T : ℝ} (hT : 0 < T)
    (x0 v0 x1 v1 : Vec d) :
    IsSkeleton (hermitePosition T x0 v0 x1 v1)
      (hermiteVelocity T x0 v0 x1 v1)
      (6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
        4 * vecEuclideanNorm (v1 - v0) / T) 0 T := by
  have hv := (contDiff_hermiteVelocity T x0 v0 x1 v1).continuous
  refine ⟨hv.continuousOn, fun s _ =>
    (hasDerivAt_hermitePosition hT.ne' x0 v0 x1 v1 s).hasDerivWithinAt, ?_⟩
  apply euclidean_lipschitz_of_derivative
    (show Continuous (hermiteAcceleration T x0 v0 x1 v1) by
      unfold hermiteAcceleration
      fun_prop)
    (hasDerivAt_hermiteVelocity hT.ne' x0 v0 x1 v1)
  exact fun s hs => hermiteAcceleration_bound hT x0 v0 x1 v1 hs

/-- A uniformly close path's halved corridor lies in the original full corridor. -/
theorem corridor_half_subset_of_approximation
    (tminus a b kx kv eps : ℝ) (x v y w : ℝ → Vec d)
    (hex : eps ≤ kx / 2) (hev : eps ≤ kv / 2)
    (hclose : ∀ s ∈ Icc a b, vecEuclideanNorm (y s - x s) < eps ∧
      vecEuclideanNorm (w s - v s) < eps) :
    corridor tminus a b (kx / 2) (kv / 2) y w ⊆ corridor tminus a b kx kv x v := by
  intro P hP
  obtain ⟨ht, hx, hv⟩ := hP
  have hc := hclose (P.time - tminus) ht
  refine ⟨ht, ?_, ?_⟩
  · have heq : P.position - x (P.time - tminus) =
        (P.position - y (P.time - tminus)) + (y (P.time - tminus) - x (P.time - tminus)) :=
      by abel
    rw [heq]
    apply (vecEuclideanNorm_add_le _ _).trans
    linarith
  · have heq : P.velocity - v (P.time - tminus) =
        (P.velocity - w (P.time - tminus)) + (w (P.time - tminus) - v (P.time - tminus)) :=
      by abel
    rw [heq]
    apply (vecEuclideanNorm_add_le _ _).trans
    linarith

/-- The tangent-line position error has exactly the source coefficient one half. -/
theorem skeleton_position_remainder_le {x v : ℝ → Vec d} {H : ℝ}
    (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (s b : ℝ) (hsb : s ≤ b) :
    vecEuclideanNorm (x s - x b - (s - b) • v b) ≤ H * (b - s) ^ 2 / 2 := by
  have hsk : IsSkeleton x v H s b :=
    ⟨hv.continuousOn, fun t _ => (hkin t).hasDerivWithinAt, fun t _ r _ => hLip t r⟩
  have hpos := hsk.position_eq_integral (show b ∈ Icc s b from ⟨hsb, le_rfl⟩)
  have hint : IntervalIntegrable (fun t => v t - v b) volume s b :=
    (hv.intervalIntegrable s b).sub intervalIntegrable_const
  have hI : (∫ t in s..b, v t - v b) = x b - x s - (b - s) • v b := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable s b) intervalIntegrable_const,
      intervalIntegral.integral_const]
    rw [hpos]
    abel_nf
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he := e.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change (∫ t in s..b, e (v t - v b)) = e (∫ t in s..b, v t - v b) at he
  have hc := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t => e (v t - v b)) hsb
  have hc1 : Continuous (fun t => ‖e (v t - v b)‖) :=
    (e.continuous.comp (hv.sub continuous_const)).norm
  have hc2 : Continuous (fun t : ℝ => H * (b - t)) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) hsb (hc1.intervalIntegrable s b)
    (hc2.intervalIntegrable s b) (fun t ht => show ‖e (v t - v b)‖ ≤ H * (b - t) from by
      change ‖(v t - v b).toHilbertVec‖ ≤ H * (b - t)
      rw [← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
      have h := hLip t b
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
      simpa only [neg_sub] using h)
  have hid : IntervalIntegrable (fun t : ℝ => t) volume s b :=
    continuous_id.intervalIntegrable s b
  have hi : (∫ t in s..b, H * (b - t)) = H * (b - s) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hb := hc.trans (hm.trans_eq hi)
  rw [he] at hb
  have hneg : x s - x b - (s - b) • v b = -(x b - x s - (b - s) • v b) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hneg, vecEuclideanNorm_neg, ← hI, Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  exact hb

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
