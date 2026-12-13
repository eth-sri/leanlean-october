module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Gauge
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi

public import Mathlib.Topology.Compactness.Compact
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# The regularized translated radial seed in Appendix C

All squared lengths in this module are Euclidean squared lengths on the native carrier.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

open scoped BigOperators

section
variable {d : ℕ}

/-- The positive quantity inside the seed's real power. -/
def seedBase (sigma : ℝ) (y e : PDE.Vec d) : ℝ :=
  sigma ^ 2 + PDE.vecNormSq (y - e)

/-- The literal seed of Appendix C. -/
def seed (alpha C₀ sigma : ℝ) (y e : PDE.Vec d) : ℝ :=
  C₀ + Real.rpow (seedBase sigma y e) (alpha / 2)

/-- The seed base is strictly positive when the regularization parameter is positive. -/
theorem seedBase_pos sigma (hsigma : 0 < sigma)
    (y e : PDE.Vec d) : 0 < seedBase sigma y e := add_pos_of_pos_of_nonneg (sq_pos_of_pos hsigma) (PDE.vecNormSq_nonneg _)

/-- The literal seed is positive for a nonnegative additive constant. -/
theorem seed_pos alpha C₀ sigma (hC₀ : 0 ≤ C₀)
    (hsigma : 0 < sigma) (y e : PDE.Vec d) : 0 < seed alpha C₀ sigma y e :=
      add_pos_of_nonneg_of_pos hC₀ (Real.rpow_pos_of_pos
        (seedBase_pos sigma hsigma y e) _)

/-- The regularized seed is smooth jointly in its two native vector variables. -/
theorem contDiff_seed alpha C₀ sigma (hsigma : 0 < sigma) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : PDE.Vec d × PDE.Vec d => seed alpha C₀ sigma q.1 q.2) := by
  have hb : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : PDE.Vec d × PDE.Vec d => seedBase sigma q.1 q.2) := by
    unfold seedBase PDE.vecNormSq PDE.vecDot
    fun_prop
  exact contDiff_const.add (hb.rpow_const_of_ne fun q =>
    (seedBase_pos sigma hsigma q.1 q.2).ne')

/-- The radial Hessian eigenvalue of the seed. -/
def seedRadialEigenvalue (alpha sigma : ℝ) (y e : PDE.Vec d) : ℝ :=
  alpha * Real.rpow (seedBase sigma y e) (alpha / 2 - 2) *
    (sigma ^ 2 - (1 - alpha) * PDE.vecNormSq (y - e))

/-- The Euclidean dot product with a fixed vector as a continuous linear map. -/
def seedDotLinear (z : PDE.Vec d) : PDE.Vec d →L[ℝ] ℝ :=
  ∑ i : Fin d, z i • ContinuousLinearMap.proj i

/-- Evaluation of the dot-product continuous linear map. -/
theorem seedDotLinear_apply (z w : PDE.Vec d) :
    seedDotLinear z w = PDE.vecDot z w := by
  simp [seedDotLinear, PDE.vecDot]

/-- The exact Frechet derivative of the seed base. -/
theorem hasFDerivAt_seedBase sigma (y e : PDE.Vec d) :
    HasFDerivAt (fun z => seedBase sigma z e) (2 • seedDotLinear (y - e)) y := by
  have hi i : HasFDerivAt (fun z => (z i - e i) ^ 2)
      ((2 * (y i - e i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) y := by
    convert ((hasFDerivAt_apply (𝕜 := ℝ) i y).sub_const
      (e i)).pow 2 using 1
    simp
  have hh := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_add
    (sigma ^ 2)
  convert hh using 1
  · simp [seedBase, PDE.vecNormSq_eq_sum_sq]
  · ext w
    simp [seedDotLinear, Finset.mul_sum, mul_assoc]

/-- The first seed derivative applied to a native vector. -/
theorem fderiv_seed_apply (alpha C₀ sigma : ℝ) (hsigma : 0 < sigma)
    (y e w : PDE.Vec d) :
    fderiv ℝ (fun z => seed alpha C₀ sigma z e) y w =
      alpha * Real.rpow (seedBase sigma y e) (alpha / 2 - 1) *
        PDE.vecDot (y - e) w := by
  rw [(show HasFDerivAt (seed alpha C₀ sigma · e) ((alpha * Real.rpow (seedBase sigma y e) (alpha / 2 - 1)) • seedDotLinear (y - e)) y from by
      have hh := ((hasFDerivAt_seedBase sigma y e).rpow_const
        (p := alpha / 2) (Or.inl (seedBase_pos sigma hsigma y e).ne')).const_add C₀
      convert hh using 1
      · rfl
      · ext w
        simp only [smul_apply, smul_eq_mul, Real.rpow_eq_pow]
        ring).fderiv]
  simp [smul_apply, smul_eq_mul, seedDotLinear_apply]

/-- The rank-one expression for the seed's velocity Hessian. -/
def seedHessianForm (alpha sigma : ℝ) (y e w u : PDE.Vec d) : ℝ :=
  alpha * Real.rpow (seedBase sigma y e) (alpha / 2 - 1) * PDE.vecDot w u +
    alpha * (alpha - 2) * Real.rpow (seedBase sigma y e) (alpha / 2 - 2) *
      PDE.vecDot (y - e) w * PDE.vecDot (y - e) u

section
variable (alpha C₀ sigma : ℝ) (hsigma : 0 < sigma)
include hsigma

/-- The differentiated seed first derivative, with an explicit linear-map value. -/
theorem hasFDerivAt_seed_first
    (y e w : PDE.Vec d) :
    HasFDerivAt (fun z => fderiv ℝ (fun a => seed alpha C₀ sigma a e) z w)
      ((PDE.vecDot (y - e) w *
          (alpha * (alpha - 2) * Real.rpow (seedBase sigma y e) (alpha / 2 - 2))) •
        seedDotLinear (y - e) +
        (alpha * Real.rpow (seedBase sigma y e) (alpha / 2 - 1)) • seedDotLinear w)
      y := by
  have hp := ((hasFDerivAt_seedBase sigma y e).rpow_const (p := alpha / 2 - 1)
    (Or.inl (seedBase_pos sigma hsigma y e).ne')).const_mul alpha
  have hd : HasFDerivAt (fun z => PDE.vecDot (z - e) w) (seedDotLinear w) y := by
    have hh := ((seedDotLinear w).hasFDerivAt (x := y)).sub_const (PDE.vecDot w e)
    convert hh using 1
    ext z
    simp [seedDotLinear_apply, PDE.vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
  have hh := hp.mul hd
  have hexp : alpha / 2 - 1 - 1 = alpha / 2 - 2 := by ring
  convert hh using 1
  · ext z
    exact fderiv_seed_apply alpha C₀ sigma hsigma z e w
  · ext u
    simp only [smul_apply, smul_eq_mul, add_apply,
      Real.rpow_eq_pow, hexp]
    ring

section
variable (y e w u : PDE.Vec d)

/-- The exact seed Hessian, evaluated on two arbitrary native directions. -/
theorem seed_hessian :
    fderiv ℝ (fun z => fderiv ℝ (fun a => seed alpha C₀ sigma a e) z w) y u =
      seedHessianForm alpha sigma y e w u := by
  rw [(hasFDerivAt_seed_first alpha C₀ sigma hsigma y e w).fderiv]
  simp [seedHessianForm, smul_apply, smul_eq_mul, add_apply, seedDotLinear_apply]
  ring

end

/-- The seed Hessian has its stated radial eigenvalue on the translated radial vector. -/
theorem seed_hessian_radial
    (y e u : PDE.Vec d) :
    fderiv ℝ (fun z => fderiv ℝ (fun a => seed alpha C₀ sigma a e) z (y - e)) y u =
      seedRadialEigenvalue alpha sigma y e * PDE.vecDot (y - e) u := by
  rw [seed_hessian alpha C₀ sigma hsigma]
  have hpower : Real.rpow (seedBase sigma y e) (alpha / 2 - 1) =
      Real.rpow (seedBase sigma y e) (alpha / 2 - 2) * seedBase sigma y e := by
    simp [Real.rpow_eq_pow]
    calc
      seedBase sigma y e ^ (alpha / 2 - 1) =
          seedBase sigma y e ^ (alpha / 2 - 2 + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (seedBase_pos sigma hsigma y e), Real.rpow_one]
  simp only [seedHessianForm, seedRadialEigenvalue, hpower, PDE.vecNormSq]
  unfold seedBase PDE.vecNormSq
  ring

end

end

/-!
# Euclidean coordinates of the homogeneous ansatz

The native vector norm is never used for the source's radial coordinates.
-/

section
variable {d : ℕ}

/-- The unit Euclidean position direction, defined by the literal normalization. -/
def positionDirection (x : PDE.Vec d) : PDE.Vec d :=
  (PDE.vecEuclideanNorm x)⁻¹ • x

/-- Velocity normalized by the cube root of the Euclidean position radius. -/
def normalizedVelocity (x v : PDE.Vec d) : PDE.Vec d :=
  Real.rpow (PDE.vecEuclideanNorm x) (-(1 / 3 : ℝ)) • v

/-- The literal homogeneous ansatz on nonzero positions. -/
def homogeneousAnsatz (alpha : ℝ)
    (phi : PDE.Vec d → PDE.Vec d → ℝ) (x v : PDE.Vec d) : ℝ :=
  Real.rpow (PDE.vecEuclideanNorm x) (alpha / 3) *
    phi (normalizedVelocity x v) (positionDirection x)

end

/-!
# The literal radial interpolation in Appendix C

The scalar bump is composed with the squared Euclidean radius. Its inner and outer
levels are one and four, giving the source's radii R and 2R.
-/

/-- Fixed smooth scalar bump for the squared radial variable. -/
def squaredRadiusBump : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

section
variable {d : ℕ}

/-- The radial cutoff of Appendix C, using the Euclidean squared length. -/
def radialCutoff (R : ℝ) (y : PDE.Vec d) : ℝ :=
  squaredRadiusBump (PDE.vecNormSq y / R ^ 2)

/-- The source's radial power profile. -/
def radialProfile (alpha : ℝ) (y : PDE.Vec d) : ℝ :=
  Real.rpow (PDE.vecNormSq y) (alpha / 2)

/-- The literal interpolation of the translated seed with the radial profile. -/
def cutoffProfile (alpha C₀ sigma R : ℝ) (y e : PDE.Vec d) : ℝ :=
  radialProfile alpha y + radialCutoff R y * (seed alpha C₀ sigma y e - radialProfile alpha y)

section
variable (alpha C₀ sigma R : ℝ) (hR : 0 < R) (y e : PDE.Vec d)
include hR

/-- The cutoff profile equals the seed on the closed inner ball. -/
theorem cutoffProfile_eq_seed (hy : PDE.vecEuclideanNorm y ≤ R) :
    cutoffProfile alpha C₀ sigma R y e = seed alpha C₀ sigma y e := by
  unfold cutoffProfile
  rw [show radialCutoff R y = 1 from by
      apply squaredRadiusBump.one_of_mem_closedBall
      have hpos := sq_pos_of_pos hR
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (PDE.vecNormSq_nonneg y) hpos.le),
        squaredRadiusBump] using (div_le_one hpos).mpr (by
          rw [← PDE.vecEuclideanNorm_sq]
          exact pow_le_pow_left₀ (PDE.vecEuclideanNorm_nonneg y) hy 2)]
  ring

/-- The cutoff profile equals the radial profile on the closed outer region. -/
theorem cutoffProfile_eq_radial (hy : 2 * R ≤ PDE.vecEuclideanNorm y) :
    cutoffProfile alpha C₀ sigma R y e = radialProfile alpha y := by
  unfold cutoffProfile
  rw [show radialCutoff R y = 0 from by
      apply squaredRadiusBump.zero_of_le_dist
      have hpos := sq_pos_of_pos hR
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (PDE.vecNormSq_nonneg y) hpos.le), squaredRadiusBump] using
        (le_div_iff₀ hpos).mpr (by
          rw [← PDE.vecEuclideanNorm_sq]
          nlinarith [PDE.vecEuclideanNorm_nonneg y])]
  ring

end

/-- The cutoff is smooth on the entire native velocity space. -/
theorem contDiff_radialCutoff R :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (d := d) R) := by
  apply squaredRadiusBump.contDiff.comp
  unfold PDE.vecNormSq PDE.vecDot
  fun_prop

/-- The radial profile is positive away from the velocity origin. -/
theorem radialProfile_pos alpha (y : PDE.Vec d) (hy : y ≠ 0) :
    0 < radialProfile alpha y := by
  apply Real.rpow_pos_of_pos
  exact (PDE.vecNormSq_nonneg y).lt_of_ne' (PDE.vecNormSq_eq_zero_iff.not.mpr hy)

/-- The interpolation is strictly positive, including at velocity zero. -/
theorem cutoffProfile_pos alpha C₀ sigma R (hC₀ : 0 ≤ C₀)
    (hsigma : 0 < sigma) (hR : 0 < R) (y e : PDE.Vec d) :
    0 < cutoffProfile alpha C₀ sigma R y e := by
  by_cases hy : y = 0
  · rw [cutoffProfile_eq_seed alpha C₀ sigma R hR y e]
    · exact seed_pos alpha C₀ sigma hC₀ hsigma y e
    · simp [hy, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot, hR.le]
  · have hrad := radialProfile_pos alpha y hy
    obtain ⟨hchi0, hchi1⟩ : radialCutoff R y ∈ Set.Icc 0 1 :=
      ⟨squaredRadiusBump.nonneg, squaredRadiusBump.le_one⟩
    unfold cutoffProfile
    by_cases hc : radialCutoff R y = 0
    · simp [hc, hrad]
    · have hh := mul_pos (lt_of_le_of_ne hchi0 (Ne.symm hc)) (seed_pos alpha C₀ sigma hC₀ hsigma y e)
      have hr := mul_nonneg (sub_nonneg.mpr hchi1) hrad.le
      nlinarith

/-- The interpolation is smooth jointly, including where its radial summands are singular. -/
theorem contDiff_cutoffProfile alpha C₀ sigma R
    (hsigma : 0 < sigma) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : PDE.Vec d × PDE.Vec d => cutoffProfile alpha C₀ sigma R q.1 q.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hy : PDE.vecEuclideanNorm q.1 < R
  · apply (contDiff_seed alpha C₀ sigma hsigma).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(PDE.continuous_vecEuclideanNorm.comp continuous_fst).continuousAt.eventually_lt_const hy] with z hz
    exact cutoffProfile_eq_seed alpha C₀ sigma R hR z.1 z.2 hz.le
  · have hbase : PDE.vecNormSq q.1 ≠ 0 := PDE.vecNormSq_eq_zero_iff.not.mpr (by
      intro hzero
      apply hy
      simpa [hzero, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot] using hR)
    have hr : ContDiffAt ℝ (⊤ : ℕ∞)
        (radialProfile alpha ·.1) q := (PDE.contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne hbase
    exact hr.add ((((contDiff_radialCutoff R).comp contDiff_fst).contDiffAt).mul ((contDiff_seed alpha C₀ sigma hsigma).contDiffAt.sub hr))

end

/-!
# Exact radial jets for the exterior of the Appendix C cutoff

These formulas use Euclidean dot products on the native coordinate carrier.
-/

section
variable {d : ℕ}

/-- The radial Hessian as a rank-one perturbation of the Euclidean identity. -/
def radialHessianForm (alpha : ℝ) (y w u : PDE.Vec d) : ℝ :=
  alpha * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 1) * PDE.vecDot w u +
    alpha * (alpha - 2) * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 2) *
      PDE.vecDot y w * PDE.vecDot y u

/-- Differentiating the first radial jet gives the exact second jet. -/
theorem hasFDerivAt_radialProfile_first alpha (y w : PDE.Vec d)
    (hy : y ≠ 0) :
    HasFDerivAt (fun z => fderiv ℝ (radialProfile alpha) z w)
      ((PDE.vecDot y w *
          (alpha * (alpha - 2) * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 2))) •
        seedDotLinear y +
        (alpha * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 1)) • seedDotLinear w) y := by
  have hb := by
    simpa [seedBase]
      using hasFDerivAt_seedBase 0 y 0
  have hd : HasFDerivAt (PDE.vecDot · w) (seedDotLinear w) y := by
    convert (seedDotLinear w).hasFDerivAt using 1
    ext z
    simp [seedDotLinear_apply, PDE.vecDot, mul_comm]
  have hh := ((hb.rpow_const (p := alpha / 2 - 1)
    (Or.inl (PDE.vecNormSq_eq_zero_iff.not.mpr hy))).const_mul alpha).mul hd
  have hexp : alpha / 2 - 1 - 1 = alpha / 2 - 2 := by ring
  have hformula : HasFDerivAt
      (fun z => alpha * Real.rpow (PDE.vecNormSq z) (alpha / 2 - 1) * PDE.vecDot z w)
      ((PDE.vecDot y w *
          (alpha * (alpha - 2) * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 2))) •
        seedDotLinear y +
        (alpha * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 1)) • seedDotLinear w) y := by
    convert hh using 1
    ext u
    simp only [smul_apply, smul_eq_mul, add_apply, two_smul, Real.rpow_eq_pow, hexp]
    ring
  apply hformula.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  rw [(show HasFDerivAt (radialProfile alpha) ((alpha * Real.rpow (PDE.vecNormSq z) (alpha / 2 - 1)) • seedDotLinear z) z from by
      have hb := by
        simpa [seedBase]
          using hasFDerivAt_seedBase 0 z 0
      convert hb.rpow_const
        (Or.inl (PDE.vecNormSq_eq_zero_iff.not.mpr hz)) using 1
      · rfl
      · ext w
        simp only [smul_apply, smul_eq_mul, two_smul, add_apply, Real.rpow_eq_pow]
        ring).fderiv]
  simp [smul_apply, smul_eq_mul, seedDotLinear_apply]

/-- The exterior radial Hessian evaluated on arbitrary directions. -/
theorem radialProfile_hessian alpha (y w u : PDE.Vec d)
    (hy : y ≠ 0) :
    fderiv ℝ (fun z => fderiv ℝ (radialProfile alpha) z w) y u =
      radialHessianForm alpha y w u := by
  rw [(hasFDerivAt_radialProfile_first alpha y w hy).fderiv]
  simp [radialHessianForm, smul_apply, smul_eq_mul, add_apply, seedDotLinear_apply]
  ring

end

/-- The radial direction is strictly negative when alpha is between zero and one. -/
theorem radialHessian_radial_neg {d} alpha (ha : 0 < alpha)
    (ha1 : alpha < 1) (y : PDE.Vec d) (hy : y ≠ 0) :
    radialHessianForm alpha y y y < 0 := by
  have hypos :=
    (PDE.vecNormSq_nonneg y).lt_of_ne' (PDE.vecNormSq_eq_zero_iff.not.mpr hy)
  have hpower : Real.rpow (PDE.vecNormSq y) (alpha / 2 - 1) =
      Real.rpow (PDE.vecNormSq y) (alpha / 2 - 2) * PDE.vecNormSq y := by
    simp [Real.rpow_eq_pow]
    calc
      PDE.vecNormSq y ^ (alpha / 2 - 1) =
          PDE.vecNormSq y ^ (alpha / 2 - 2 + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hypos, Real.rpow_one]
  have heq : radialHessianForm alpha y y y =
      alpha * Real.rpow (PDE.vecNormSq y) (alpha / 2 - 2) *
        PDE.vecNormSq y ^ 2 * (alpha - 1) := by
    unfold radialHessianForm
    rw [hpower]
    unfold PDE.vecNormSq
    ring
  rw [heq]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hypos _)) (sq_pos_of_pos hypos))
    (sub_neg.mpr ha1)

/-!
# Fixed-annulus coordinates for the cutoff Hessian

The shift and regularization shrink with the inverse cutoff radius. The additive
constant is kept as an independent parameter so that all velocity jets remain smooth.
-/

section
variable {d : ℕ}

/-- The cutoff interpolation on a fixed annulus, with independent constant and scale. -/
def rescaledCutoff (alpha sigma s t : ℝ) (e z : PDE.Vec d) : ℝ :=
  radialProfile alpha z + radialCutoff 1 z *
    (s + Real.rpow (seedBase (t * sigma) z (t • e)) (alpha / 2) - radialProfile alpha z)

/-- The zero-parameter interpolation is exactly the radial profile. -/
theorem rescaledCutoff_zero alpha sigma (e z : PDE.Vec d) :
    rescaledCutoff alpha sigma 0 0 e z = radialProfile alpha z := by
  simp [rescaledCutoff, seedBase, radialProfile]

section
variable (alpha sigma : ℝ) (p : (ℝ × ℝ × PDE.Vec d) × PDE.Vec d) (hz : p.2 ≠ 0)
  (hb : seedBase (p.1.2.1 * sigma) p.2 (p.1.2.1 • p.1.2.2) ≠ 0)
include hz hb

/-- The fixed-annulus family is smooth wherever both radial power bases are positive. -/
theorem contDiffAt_rescaledCutoff :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ × PDE.Vec d) × PDE.Vec d =>
        rescaledCutoff alpha sigma q.1.1 q.1.2.1 q.1.2.2 q.2) p := by
  have hr : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ × PDE.Vec d) × PDE.Vec d => radialProfile alpha q.2) p :=
    (PDE.contDiff_vecNormSq.comp contDiff_snd).contDiffAt.rpow_const_of_ne
      (PDE.vecNormSq_eq_zero_iff.not.mpr hz)
  have hbase : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ × PDE.Vec d) × PDE.Vec d =>
        seedBase (q.1.2.1 * sigma) q.2 (q.1.2.1 • q.1.2.2)) := by
    unfold seedBase PDE.vecNormSq PDE.vecDot
    fun_prop
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => q.1.1) p := by fun_prop
  exact hr.add (((contDiff_radialCutoff 1).comp contDiff_snd).contDiffAt.mul
    ((hs.add (hbase.contDiffAt.rpow_const_of_ne hb)).sub hr))

/-- The velocity Hessian is continuous jointly at every regular parameter point. -/
theorem continuousAt_rescaledCutoff_hessian
    w u :
    ContinuousAt
      (fun q : (ℝ × ℝ × PDE.Vec d) × PDE.Vec d =>
        fderiv ℝ (fun z =>
          fderiv ℝ (rescaledCutoff alpha sigma q.1.1 q.1.2.1 q.1.2.2) z w) q.2 u) p := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => (q.1.1, q.2))
      (p, p.2) := by fun_prop
  exact (((((show ContDiffAt ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (rescaledCutoff alpha sigma q.1.1 q.1.2.1 q.1.2.2) q.2) p from by
      have hc : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q => (q.1.1, q.2))
          (p, p.2) := by fun_prop
      exact ((contDiffAt_rescaledCutoff alpha sigma p hz hb).comp (p, p.2) hc).fderiv contDiffAt_snd (by simp)).clm_apply contDiffAt_const).comp (p, p.2) hc).fderiv (m := 0) contDiffAt_snd (by simp)).clm_apply
    contDiffAt_const).continuousAt

end

end

/-! # Exact dilation identities for the cutoff interpolation -/

section
variable {d : ℕ}

/-- Exact first-jet scaling for a smooth scalar function on native vectors. -/
theorem fderiv_scaledFunction F
    (hF : Differentiable ℝ F) (a R : ℝ) (z w : PDE.Vec d) :
    fderiv ℝ (fun y => a * F (R • y)) z w = a * R * fderiv ℝ F (R • z) w := by
  have hh := ((hF (R • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul R)).const_mul a
  have hh' : HasFDerivAt (fun y => a * F (R • y))
      (a • (fderiv ℝ F (R • z)).comp (R • ContinuousLinearMap.id ℝ (PDE.Vec d))) z := by
    convert hh using 1
    funext y
    rfl
  rw [hh'.fderiv]
  simp
  ring

/-- Exact Hessian scaling for a smooth scalar function on native vectors. -/
theorem hessian_scaledFunction F
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (a R : ℝ) (z w u : PDE.Vec d) :
    fderiv ℝ (fun y => fderiv ℝ (fun b => a * F (R • b)) y w) z u =
      a * R ^ 2 * fderiv ℝ (fun y => fderiv ℝ F y w) (R • z) u := by
  have heq := by
    funext y
    exact fderiv_scaledFunction F (hF.differentiable (by simp)) a R y w
  have hd : Differentiable ℝ (fderiv ℝ F · w) :=
    ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).differentiable (by simp)
  rw [heq]
  calc
    _ = a * R * R * fderiv ℝ (fderiv ℝ F · w) (R • z) u :=
      fderiv_scaledFunction (fderiv ℝ F · w) hd (a * R) R z u
    _ = _ := by ring

/-- The fixed-annulus Hessian is the physical cutoff Hessian times a positive scalar. -/
theorem rescaledCutoff_hessian alpha C₀ sigma R
    (hsigma : 0 < sigma) (hR : 0 < R) (e z w u : PDE.Vec d) :
    fderiv ℝ (fun a => fderiv ℝ
      (rescaledCutoff alpha sigma (C₀ / Real.rpow R alpha) R⁻¹ e) a w) z u =
      (Real.rpow R alpha)⁻¹ * R ^ 2 *
        fderiv ℝ (fun a => fderiv ℝ (fun b => cutoffProfile alpha C₀ sigma R b e) a w)
          (R • z) u := by
  have heq : rescaledCutoff alpha sigma (C₀ / Real.rpow R alpha) R⁻¹ e =
      (fun b => (Real.rpow R alpha)⁻¹ * cutoffProfile alpha C₀ sigma R (R • b) e) := by
    funext b
    have cutoffProfile_dilate_rescaled :
      cutoffProfile alpha C₀ sigma R (R • b) e =
      Real.rpow R alpha * rescaledCutoff alpha sigma
        (C₀ / Real.rpow R alpha) R⁻¹ e b := by
      have hr : 0 < Real.rpow R alpha := Real.rpow_pos_of_pos hR _
      have hrad : radialProfile alpha (R • b) = Real.rpow R alpha * radialProfile alpha b := by
        unfold radialProfile
        rw [PDE.vecNormSq_smul]
        simp [Real.rpow_eq_pow]
        rw [Real.mul_rpow (sq_nonneg R) (PDE.vecNormSq_nonneg b),
          ← Real.rpow_natCast_mul hR.le]
        norm_num only [Nat.cast_ofNat]
        congr 2
        ring
      have hseed : Real.rpow (seedBase sigma (R • b) e) (alpha / 2) =
          Real.rpow R alpha * Real.rpow (seedBase (R⁻¹ * sigma) b (R⁻¹ • e)) (alpha / 2) := by
        rw [show seedBase sigma (R • b) e = R ^ 2 * seedBase (R⁻¹ * sigma) b (R⁻¹ • e) from by
            have heq : R • b - e = R • (b - R⁻¹ • e) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
            unfold seedBase
            rw [heq, PDE.vecNormSq_smul]
            field_simp]
        simp [Real.rpow_eq_pow]
        have hn : 0 ≤ seedBase (R⁻¹ * sigma) b (R⁻¹ • e) := add_nonneg (sq_nonneg _) (PDE.vecNormSq_nonneg _)
        rw [Real.mul_rpow (sq_nonneg R) hn, ← Real.rpow_natCast_mul hR.le]
        norm_num only [Nat.cast_ofNat]
        congr 2
        ring
      unfold cutoffProfile rescaledCutoff seed
      rw [hrad, show radialCutoff R (R • b) = radialCutoff 1 b from by
          unfold radialCutoff
          rw [PDE.vecNormSq_smul]
          congr 1
          field_simp, hseed]
      field_simp
    rw [cutoffProfile_dilate_rescaled]
    simp [Real.rpow_eq_pow]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hR alpha).ne', one_mul]
  rw [heq]
  exact hessian_scaledFunction _ ((contDiff_cutoffProfile alpha C₀ sigma R hsigma hR).comp
    (contDiff_id.prodMk contDiff_const)) _ R z w u

end

/-!
# Uniform Hessian signs on the fixed cutoff annulus

Compactness is applied to the actual differentiated interpolation, with the two
perturbation parameters tending to zero independently.
-/

/-- The velocity Hessian quadratic form of the rescaled interpolation. -/
def rescaledHessian {d : ℕ} (alpha sigma s t : ℝ) (e z w : PDE.Vec d) : ℝ :=
  fderiv ℝ (fun a => fderiv ℝ (rescaledCutoff alpha sigma s t e) a w) z w

section
variable (d : ℕ)

/-- The fixed compact annulus and Euclidean unit direction parameter. -/
def cutoffAnnulus : Set (PDE.Vec d × PDE.Vec d) :=
  {q | PDE.vecNormSq q.1 = 1 ∧ 1 ≤ PDE.vecEuclideanNorm q.2 ∧
    PDE.vecEuclideanNorm q.2 ≤ 2}

/-- The open regular region with a negative velocity Hessian direction. -/
def rescaledSignRegion (alpha sigma : ℝ) :
    Set ((PDE.Vec d × PDE.Vec d) × (ℝ × ℝ)) :=
  {q | q.1.2 ≠ 0 ∧ seedBase (q.2.2 * sigma) q.1.2 (q.2.2 • q.1.1) ≠ 0 ∧
    (∃ w, rescaledHessian alpha sigma q.2.1 q.2.2 q.1.1 q.1.2 w < 0)}

/-- Negative curvature persists locally in the regular parameter region. -/
theorem isOpen_rescaledSignRegion alpha sigma :
    IsOpen (rescaledSignRegion d alpha sigma) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨hz, hb, ⟨wn, hn⟩⟩ := hq
  have hc : Continuous (fun p : (PDE.Vec d × PDE.Vec d) × (ℝ × ℝ) =>
      ((p.2.1, p.2.2, p.1.1), p.1.2)) := by fun_prop
  have hneg := (continuousAt_rescaledCutoff_hessian alpha sigma
    ((q.2.1, q.2.2, q.1.1), q.1.2) hz hb wn wn).comp_of_eq hc.continuousAt rfl
  have hbase : Continuous (fun p : (PDE.Vec d × PDE.Vec d) × (ℝ × ℝ) =>
      seedBase (p.2.2 * sigma) p.1.2 (p.2.2 • p.1.1)) := by
    unfold seedBase PDE.vecNormSq PDE.vecDot
    fun_prop
  have hvel : Continuous (fun p : (PDE.Vec d × PDE.Vec d) × (ℝ × ℝ) => p.1.2) := by
    fun_prop
  filter_upwards [hvel.continuousAt.eventually_ne hz, hbase.continuousAt.eventually_ne hb,
    hneg.eventually_lt_const hn] with p hpz hpb hpn
  exact ⟨hpz, hpb, ⟨wn, hpn⟩⟩

/-- The source parameters enter the uniform sign neighborhood for every sufficiently large R. -/
theorem eventually_rescaled_annulus_signs alpha C₀ sigma
    (ha : 0 < alpha) (ha1 : alpha < 1) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ e z, (e, z) ∈ cutoffAnnulus d →
      (∃ w, rescaledHessian alpha sigma (C₀ / Real.rpow R alpha) R⁻¹ e z w < 0) := by
  obtain ⟨_, U, _, hU, hK, hzero, hsub⟩ := generalized_tube_lemma
    (by
      have hclosed : IsClosed (cutoffAnnulus d) :=
        (isClosed_eq (PDE.continuous_vecNormSq.comp continuous_fst) continuous_const).inter
          ((isClosed_le continuous_const (PDE.continuous_vecEuclideanNorm.comp continuous_snd)).inter
            (isClosed_le (PDE.continuous_vecEuclideanNorm.comp continuous_snd) continuous_const))
      apply (isCompact_closedBall (0 : PDE.Vec d × PDE.Vec d) 2).of_isClosed_subset hclosed
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have he : PDE.vecEuclideanNorm q.1 = 1 := by
        unfold PDE.vecEuclideanNorm
        rw [hq.1]
        norm_num
      exact max_le ((PDE.norm_le_vecEuclideanNorm _).trans (by linarith))
        ((PDE.norm_le_vecEuclideanNorm _).trans hq.2.2)) (isCompact_singleton)
    (isOpen_rescaledSignRegion d alpha sigma)
    (by
      rintro ⟨⟨e, z⟩, p⟩ ⟨hz, hp⟩
      have hp0 : p = (0, 0) := Set.mem_singleton_iff.mp hp
      subst p
      have hz0 : z ≠ 0 := by
        intro hzero
        have hh := hz.2.1
        simp [hzero, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot] at hh
        norm_num at hh
      have heq := by
        funext a
        exact rescaledCutoff_zero alpha sigma e a
      have hh w : rescaledHessian alpha sigma 0 0 e z w =
          radialHessianForm alpha z w w := by
        unfold rescaledHessian
        rw [heq, radialProfile_hessian alpha z w w hz0]
      refine ⟨hz0, by
        simpa [seedBase] using PDE.vecNormSq_eq_zero_iff.not.mpr hz0, ⟨z, ?_⟩⟩
      · rw [hh]
        exact radialHessian_radial_neg alpha ha ha1 z hz0)
  have hzero := hzero (Set.mem_singleton _)
  have hsign : ∀ e z, (e, z) ∈ cutoffAnnulus d → ∀ p ∈ U,  (∃ w, rescaledHessian alpha sigma p.1 p.2 e z w < 0) := by
    intro e z hz p hp
    exact (hsub (a := ((e, z), p)) ⟨hK hz, hp⟩).2.2
  have hs : Filter.Tendsto (C₀ / Real.rpow · alpha)
      Filter.atTop (nhds 0) := by
    have hh := (tendsto_rpow_neg_atTop ha).const_mul C₀
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    simp [Real.rpow_eq_pow, Real.rpow_neg hR, div_eq_mul_inv]
  filter_upwards [(hs.prodMk_nhds tendsto_inv_atTop_zero).eventually (hU.mem_nhds hzero)] with R hR
  intro e z hz
  exact hsign e z hz (C₀ / Real.rpow R alpha, R⁻¹) hR

end

/-!
# Uniform transport positivity on the seed ball

The additive seed constant is chosen once by compactness on the position sphere
and the small velocity ball, before any point is quantified.
-/

/-- The compact small seed ball over the Euclidean position sphere. -/
def smallSeedBall (d : ℕ) : Set (PDE.Vec d × PDE.Vec d) :=
  {q | PDE.vecNormSq q.2 = 1 ∧ PDE.vecEuclideanNorm (q.1 - q.2) ≤ 1 / 4}

/-- The small seed ball is compact in the inherited native topology. -/
theorem isCompact_smallSeedBall d : IsCompact (smallSeedBall d) := by
  have hclosed : IsClosed (smallSeedBall d) :=
    (isClosed_eq (PDE.continuous_vecNormSq.comp continuous_snd) continuous_const).inter
      (isClosed_le (PDE.continuous_vecEuclideanNorm.comp (continuous_fst.sub continuous_snd))
        continuous_const)
  apply (isCompact_closedBall (0 : PDE.Vec d × PDE.Vec d) 2).of_isClosed_subset hclosed
  intro q hq
  obtain ⟨he, hy⟩ := hq
  have hen : PDE.vecEuclideanNorm q.2 = 1 := by simp [PDE.vecEuclideanNorm, he]
  have he' := by simpa [hen] using PDE.norm_le_vecEuclideanNorm q.2
  have hy' := (PDE.norm_le_vecEuclideanNorm _).trans hy
  have htri := by
    simpa using norm_add_le (q.1 - q.2) q.2
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> linarith

/-! # Hessian sign control for the actual Appendix C cutoff -/

section
variable {d : ℕ}

/-- The velocity Hessian quadratic form of the actual cutoff. -/
def cutoffHessian (alpha C₀ sigma R : ℝ) (y e w : PDE.Vec d) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ (fun a => cutoffProfile alpha C₀ sigma R a e) z w) y w

/-- Two locally equal functions have equal scalar second directional derivatives. -/
theorem hessian_eq_of_eventuallyEq (F G : PDE.Vec d → ℝ)
    y w u (h : F =ᶠ[nhds y] G) :
    fderiv ℝ (fun z => fderiv ℝ F z w) y u =
      fderiv ℝ (fun z => fderiv ℝ G z w) y u := by
  have hh : (fderiv ℝ F · w) =ᶠ[nhds y] (fderiv ℝ G · w) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (· w) hz
  exact congrArg (· u) (hh.fderiv_eq (𝕜 := ℝ))

section
variable (alpha C₀ sigma R : ℝ) (hR : 0 < R) (y e w : PDE.Vec d)
include hR

/-- The actual cutoff has the seed Hessian in the open inner ball. -/
theorem cutoffHessian_eq_seed (hy : PDE.vecEuclideanNorm y < R) :
    cutoffHessian alpha C₀ sigma R y e w =
      fderiv ℝ (fun z => fderiv ℝ (fun a => seed alpha C₀ sigma a e) z w) y w := by
  apply hessian_eq_of_eventuallyEq
  filter_upwards [PDE.continuous_vecEuclideanNorm.continuousAt.eventually_lt_const hy]
    with z hz
  exact cutoffProfile_eq_seed alpha C₀ sigma R hR z e hz.le

/-- The actual cutoff has the radial Hessian in the open outer region. -/
theorem cutoffHessian_eq_radial (hy : 2 * R < PDE.vecEuclideanNorm y) :
    cutoffHessian alpha C₀ sigma R y e w =
      fderiv ℝ (fun z => fderiv ℝ (radialProfile alpha) z w) y w := by
  apply hessian_eq_of_eventuallyEq
  filter_upwards [PDE.continuous_vecEuclideanNorm.continuousAt.eventually_const_lt hy]
    with z hz
  exact cutoffProfile_eq_radial alpha C₀ sigma R hR z e hz.le

end

end

section
variable (d : ℕ) (alpha C₀ sigma : ℝ) (ha : 0 < alpha) (ha1 : alpha < 1)
  (hsigma : 0 < sigma)
include ha ha1 hsigma

/-- For sufficiently large R the actual cutoff has a negative Hessian direction on its closed annulus. -/
theorem eventually_cutoff_annulus_signs :
    ∀ᶠ R : ℝ in Filter.atTop, 2 < R ∧ ∀ y e : PDE.Vec d,
      PDE.vecNormSq e = 1 → R ≤ PDE.vecEuclideanNorm y →
      PDE.vecEuclideanNorm y ≤ 2 * R →
      (∃ w, cutoffHessian alpha C₀ sigma R y e w < 0) := by
  filter_upwards [eventually_rescaled_annulus_signs d alpha C₀ sigma ha ha1,
    Filter.eventually_gt_atTop 2] with R hsign hR2
  have hR : 0 < R := lt_trans (by norm_num) hR2
  refine ⟨hR2, ?_⟩
  intro y e he hyR hy2R
  let z := R⁻¹ • y
  have hnorm : PDE.vecEuclideanNorm z = PDE.vecEuclideanNorm y / R := by
    simp [z, PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv, mul_comm]
  have hRz : R • z = y := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hp : 0 < (Real.rpow R alpha)⁻¹ * R ^ 2 :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hR _)) (sq_pos_of_pos hR)
  obtain ⟨wn, hwn⟩ := hsign e z (by
    refine ⟨he, ?_, ?_⟩
    · rw [hnorm]
      exact (le_div_iff₀ hR).mpr (by simpa using hyR)
    · rw [hnorm]
      exact (div_le_iff₀ hR).mpr hy2R)
  have hh w : rescaledHessian alpha sigma
      (C₀ / Real.rpow R alpha) R⁻¹ e z w =
      (Real.rpow R alpha)⁻¹ * R ^ 2 * cutoffHessian alpha C₀ sigma R y e w := by
    unfold rescaledHessian cutoffHessian
    rw [rescaledCutoff_hessian alpha C₀ sigma R hsigma hR, hRz]
  rw [hh] at hwn
  exact ⟨wn, lt_of_not_ge fun h => hwn.not_ge (mul_nonneg hp.le h)⟩

end

/-- A strictly negative Hessian direction exists outside the small seed ball for large R. -/
theorem eventually_cutoff_negative_direction d
    alpha C₀ sigma (ha : 0 < alpha) (ha1 : alpha < 1) (hsigma : 0 < sigma)
    (hsq : sigma ^ 2 < (1 - alpha) / 16) :
    ∀ᶠ R : ℝ in Filter.atTop, 2 < R ∧ ∀ y e : PDE.Vec d,
      PDE.vecNormSq e = 1 → 1 / 4 < PDE.vecEuclideanNorm (y - e) →
      ∃ w, cutoffHessian alpha C₀ sigma R y e w < 0 := by
  filter_upwards [eventually_cutoff_annulus_signs d alpha C₀ sigma ha ha1 hsigma]
    with R hR
  have hR0 : 0 < R := lt_trans (by norm_num) hR.1
  refine ⟨hR.1, ?_⟩
  intro y e he hyseed
  by_cases hy : PDE.vecEuclideanNorm y < R
  · have hnorm := PDE.vecEuclideanNorm_nonneg (y - e)
    have hsqnorm := PDE.vecEuclideanNorm_sq (y - e)
    have hlow : (1 / 16) < PDE.vecNormSq (y - e) := by nlinarith
    have hthreshold : sigma ^ 2 < (1 - alpha) * PDE.vecNormSq (y - e) := by
      have hh := mul_lt_mul_of_pos_left hlow (sub_pos.mpr ha1)
      linarith
    let w := y - e
    have hw : fderiv ℝ (fun z => fderiv ℝ (seed alpha C₀ sigma · e) z w) y w < 0 := by
      rw [seed_hessian_radial alpha C₀ sigma hsigma]
      have hn : 0 < PDE.vecNormSq (y - e) := by
        by_contra h
        rw [le_antisymm (le_of_not_gt h) (PDE.vecNormSq_nonneg _), mul_zero] at hthreshold
        exact (sq_nonneg sigma).not_gt hthreshold
      exact mul_neg_of_neg_of_pos
        ((show seedRadialEigenvalue alpha sigma y e < 0 ↔ sigma ^ 2 < (1 - alpha) * PDE.vecNormSq (y - e) from by
            unfold seedRadialEigenvalue
            have hp := mul_pos ha
              (Real.rpow_pos_of_pos (seedBase_pos sigma hsigma y e) (alpha / 2 - 2))
            simp [Real.rpow_eq_pow]
            rw [mul_neg_iff]
            simp [hp, hp.not_gt]).mpr hthreshold) hn
    exact ⟨w, by rwa [cutoffHessian_eq_seed]⟩
  · by_cases houter : 2 * R < PDE.vecEuclideanNorm y
    · have hy0 : y ≠ 0 := by
        intro hzero
        rw [PDE.vecEuclideanNorm_eq_zero_iff.mpr hzero] at houter
        linarith
      refine ⟨y, ?_⟩
      rw [cutoffHessian_eq_radial alpha C₀ sigma R hR0 y e y houter,
        radialProfile_hessian alpha y y y hy0]
      exact radialHessian_radial_neg alpha ha ha1 y hy0
    · exact (hR.2 y e he (le_of_not_gt hy) (le_of_not_gt houter))

/-- A bilinear continuous derivative is the quadratic form of its native coordinate matrix. -/
theorem dotProduct_matrix_of_bilinear {d}
    (B : PDE.Vec d →L[ℝ] PDE.Vec d →L[ℝ] ℝ) (w : PDE.Vec d) :
    dotProduct w (Matrix.mulVec (fun i k => B (Pi.single i 1) (Pi.single k 1)) w) = B w w := by
  have heq : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [heq]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp [dotProduct, Matrix.mulVec, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
