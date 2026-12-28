module

public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.FourPointWard
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.RetainedAnnuliGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DOZZ.Hypergeom.Planar.RadialCriteria
import Mathlib.MeasureTheory.Group.Measure
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.Tactic

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω E : Type*} {a : ℝ} [NormedAddCommGroup E] [MeasurableSpace Ω] {c : ℂ}
  [NormedSpace ℝ E] {P : Measure Ω} (ha : 0 < a) {b γ ε : ℝ} (ha1 : a ≤ 1) {X : Ω → Distr}
  {M : Ω → Measure ℂ} {α₁ : ℝ} (p : ℝ) {w : ℂ → ℝ} {K : ℝ} (hw : Measurable w) {α₂ r : ℝ} {x : ℂ}
  (hw0 : ∀ x, 0 ≤ w x) {α₃ : ℝ} (hK : 0 ≤ K) {z : ℂ} {m : Measure ℂ} (hγ : 0 < γ) {z₀ : ℂ}
  (hintw : Integrable w m) (hr : 0 < r) (hγ₂ : γ < 2) {εs : ℕ → ℝ} (hα₁ : α₁ < Q γ)
  (hε0 : ∀ n, 0 ≤ εs n) (hreflect : Q γ - α₁ < γ / 2) (hx : x ≠ c) (hε1 : ∀ n, εs n ≤ 1)
  (hX : IsEquatorGFF P X) (hε : Tendsto εs atTop (𝓝 0)) (hz : ‖z - z₀‖ ≤ r / 2)
  (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) {zs : ℕ → ℂ}

include ha ha1 hw0 in
/-- Domination of the softened weight times `w` near the base point. -/
theorem bpzSoft_rpow_mul_le_near (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hz : ‖z - z₀‖ ≤ 1) :
    (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ≤
      4 * ( Complex.normSq (x - z₀)  ^ a * w x) + 4 * w x :=
  (mul_le_mul_of_nonneg_right (by
      have ht0 : 0 ≤ Complex.normSq (x - z₀) := Complex.normSq_nonneg _
      have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0 hε1
      have hz2 : ‖z - z₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have htri : ‖x - z‖ ≤ ‖x - z₀‖ + ‖z - z₀‖ := Eq.trans_le (by simp) (norm_sub_le ..)
      have hsq : ‖x - z‖ ^ 2 ≤ 2 * ‖x - z₀‖ ^ 2 + 2 * ‖z - z₀‖ ^ 2 := by
        nlinarith [norm_nonneg (x - z), sq_nonneg (‖x - z₀‖ - ‖z - z₀‖)]
      have hbase : Complex.normSq (x - z) + ε ^ 2 ≤ 3 * (Complex.normSq (x - z₀) + 1) := by
        grind [Complex.normSq_eq_norm_sq]
      have h3  := (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1).trans_eq (Real.rpow_one 3)
      have h1 : (Complex.normSq (x - z₀) + 1) ^ a ≤ Complex.normSq (x - z₀) ^ a + 1 := by
        grind [Real.rpow_add_le_add_rpow, Real.one_rpow]
      have hP : 0 ≤ Complex.normSq (x - z₀) ^ a + 1 := by positivity
      calc _ ≤ 3 * (Complex.normSq (x - z₀) ^ a + 1) := (Real.rpow_le_rpow (bpzSoft_normSq_add_nonneg _ : 0 ≤ Complex.normSq (x - z) + ε ^ 2) hbase ha.le).trans ((Real.mul_rpow (by norm_num) (by positivity)).trans_le (by gcongr))
        _ ≤ 4 * (Complex.normSq (x - z₀) ^ a + 1) := by linarith) (hw0 x)).trans_eq (by ring)

include ha ha1 hw hintw in
/-- The softened mass is finite at every root within distance `1` of `z₀`, uniformly in the
softening `0 ≤ ε ≤ 1`. -/
theorem bpzSoft_integrable_near (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀)) ^ a * w x) m) (hz : ‖z - z₀‖ ≤ 1) :
    Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m := by
  refine Integrable.mono' ((hint.const_mul 4).add (hintw.const_mul 4))
    ((bpzSoft_measurable_rpow   z).mul hw).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a) (hw0 x))]
  apply bpzSoft_rpow_mul_le_near <;> assumption

include hz in
/-- If `x` is at distance at least `r` from `z₀` and the root `z` is within `r / 2` of `z₀`, then
`x` is at distance at least `r / 2` from `z`. -/
theorem bpzSoft_half_le_norm_sub (hx : r ≤ ‖x - z₀‖) : r / 2 ≤ ‖x - z‖ := by
  have h : ‖x - z₀‖ ≤ ‖x - z‖ + ‖z - z₀‖ := Eq.trans_le (by simp) (norm_add_le ..)
  linarith

include hr in
/-- The softened base `|x − z₀|² + ε²` is positive at points `x` at distance at least `r > 0`
from `z₀`. -/
theorem bpzSoft_base_pos_of_le_norm (hx : r ≤ ‖x - z₀‖) :
    0 < Complex.normSq (x - z₀) + ε ^ 2 :=
  lt_of_lt_of_le (pow_pos (by linarith) 2)  bpzSoft_norm_sq_le_base 

/-- The first derivative of the softened factor is a.e. strongly measurable in `x` (for every
`ε`, including `ε = 0`). -/
theorem bpzSoftDeriv_aestronglyMeasurable :
    AEStronglyMeasurable (fun x  => bpzSoftDeriv a ε x z) m := (((show Measurable  fun x  => Complex.normSq (x - z) + ε ^ 2  by fun_prop).pow_const _).const_mul _).aestronglyMeasurable.smul (by fun_prop)

/-- The second derivative of the softened factor is a.e. strongly measurable in `x` (for every
`ε`, including `ε = 0`). -/
theorem bpzSoftDeriv2_aestronglyMeasurable :
    AEStronglyMeasurable (fun x  => bpzSoftDeriv2 a ε x z) m := by
  have hbase : Measurable  fun x  => Complex.normSq (x - z) + ε ^ 2  := by fun_prop
  have hL : Continuous  fun x : ℂ => innerSL ℝ (x - z)  :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact (((hbase.pow_const _).const_mul _).aestronglyMeasurable.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL).aestronglyMeasurable).add
    (((hbase.pow_const _).const_mul _).aestronglyMeasurable.smul aestronglyMeasurable_const)

include ha ha1 hw hintw hε0 hε1 hε in
/-- The softened mass is continuous at `ε = 0` jointly in the root. -/
theorem bpz_tendsto_softMassReal (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀)) ^ a * w x) m) (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => bpzSoftMassReal a (εs n) w m (zs n)) atTop
      (𝓝 (bpzSoftMassReal a 0 w m z₀)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * ((Complex.normSq (x - z₀)) ^ a * w x) + 4 * w x) (Eventually.of_forall fun n =>
                                                                ((bpzSoft_measurable_rpow  _).mul hw).aestronglyMeasurable) ?_
    (by fun_prop) ?_
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually (ge_mem_nhds one_pos))] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a) (hw0 x))]
    apply bpzSoft_rpow_mul_le_near <;> grind
  · refine Eventually.of_forall fun x => ?_
    exact (((show ContinuousAt
        (fun p  => Complex.normSq (x - p.2) + p.1 ^ 2) (0, z₀) by fun_prop).rpow_const (Or.inr ha.le)).tendsto.comp (hε.prodMk_nhds hz)).mul_const _

include hw0 hK

/-- Pointwise bound of the far part of a weighted integrand: if `d` is bounded by `K P` whenever
`‖x − z₀‖ ≥ r`, then `1_{‖x − z₀‖ ≥ r} w(x) • d` is bounded by `K P w(x)`. -/
theorem bpz_norm_ite_smul_le {P : ℝ} (hP : 0 ≤ P) {d : E} (hd : r ≤ ‖x - z₀‖ → ‖d‖ ≤ K * P) :
    ‖(if r ≤ ‖x - z₀‖ then w x else 0) • d‖ ≤ K * (P * w x) := by
  have hwx := hw0 x
  by_cases hx : r ≤ ‖x - z₀‖
  · rw [ite_eq_left hx, norm_smul, Real.norm_of_nonneg hwx]
    exact (mul_le_mul_of_nonneg_left (hd hx) hwx).trans_eq (by ring)
  · rw [ite_eq_right hx, zero_smul, norm_zero]
    positivity

omit hw0

include ha ha1 hw hintw hr hε0 hε1 hε

/-- Dominated convergence for the far part of a kernel `D ε x z` which is jointly continuous in
`(ε, z)` at `(0, z₀)` for `‖x − z₀‖ ≥ r`, and bounded there by `K` times the softened weight. -/
theorem bpz_tendsto_integral_far (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀)) ^ a * w x) m) (D : ℝ → ℂ → ℂ → E) (hmeas : ∀ ε z, AEStronglyMeasurable (fun x => D ε x z) m) (hcont : ∀ x, r ≤ ‖x - z₀‖ → ContinuousAt (fun p  => D p.1 x p.2) (0, z₀)) (hbd : ∀ ε x z, r ≤ ‖x - z₀‖ → ‖z - z₀‖ ≤ r / 2 →
      ‖D ε x z‖ ≤ K * (Complex.normSq (x - z) + ε ^ 2) ^ a) (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D (εs n) x (zs n) ∂m) atTop
      (𝓝 (∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D 0 x z₀ ∂m)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * K * ((Complex.normSq (x - z₀)) ^ a * w x) + 4 * K * w x) (Eventually.of_forall fun n => (show Measurable _ by
                                                                          refine Measurable.ite ?_ hw measurable_const
                                                                          measurability).aestronglyMeasurable.smul (by fun_prop)) ?_
    (by fun_prop) ?_
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
                       (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    refine Eventually.of_forall fun x => ?_
    have h1 := bpz_norm_ite_smul_le  hw0  hK (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a)  
      (d := D ..)
      fun hx => hbd (εs n) x _ hx (hn.trans (min_le_right ..))
    have h2 := bpzSoft_rpow_mul_le_near (x := x) ha ha1 hw0 (hε0 n) (hε1 n) (hn.trans (min_le_left ..))
    nlinarith
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : r ≤ ‖x - z₀‖
    · rw [ite_eq_left hx]
      exact ((hcont x hx).tendsto.comp (hε.prodMk_nhds hz)).const_smul _
    simp [ite_eq_right hx]

omit hK in
/-- The far part of the first derivative of the softened mass is continuous at `ε = 0` jointly in
the root. -/
theorem bpz_tendsto_softMassDeriv_far (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀)) ^ a * w x) m) (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => bpzSoftMassDeriv a (εs n)
        ((fun x => if r ≤ ‖x - z₀‖ then w x else 0)) m (zs n)) atTop
      (𝓝 (bpzSoftMassDeriv a 0 (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z₀)) := by
  refine bpz_tendsto_integral_far (K := 4 * a / r) ha ha1 hw (by positivity) hintw hr hε0 hε1 hε hw0 hint _ (fun ε z => bpzSoftDeriv_aestronglyMeasurable (a := a) (ε := ε) (z := z) (m := m)) ?_ ?_ hz
  · intro x hx
    exact continuousAt_bpzSoftDeriv x (bpzSoft_base_pos_of_le_norm hr hx)
  · intro ε x z hx hz
    have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hz hx)
    have e : 2 * a / (r / 2) = 4 * a / r := by ring
    grind

omit ha ha1 hw hintw hr hε0 hε1 hε

/-- The norm of the far integral of a kernel bounded by `K` times the softened weight is at most
`K` times the softened mass. -/
theorem bpz_norm_integral_far_le (hw0 : ∀ x, 0 ≤ w x) {D : ℂ → E} (hbd : ∀ x, r ≤ ‖x - z₀‖ → ‖D x‖ ≤ K * (Complex.normSq (x - z) + ε ^ 2) ^ a) (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖∫ x, (if r ≤ ‖x - z₀‖ then w x else 0) • D x ∂m‖ ≤
      K * ∫ x, (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ∂m := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hintz.const_mul K) (Eventually.of_forall fun x => ?_)
  exact bpz_norm_ite_smul_le hw0 hK (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a)
    (hbd x)

omit hK

include ha hz hr

/-- Uniform far bound for the first derivative mass, for roots within `r / 2` of `z₀`.

The integrability of the softened weight at `z` cannot be dropped: without it `bpzSoftMassReal`
is the junk value `0`, while the derivative mass of the far part may be nonzero. For
`‖z − z₀‖ ≤ 1` and `0 ≤ ε ≤ 1` it follows from `bpzSoft_integrable_near`. -/
theorem norm_bpzSoftMassDeriv_far_le (hw0 : ∀ x, 0 ≤ w x) (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z‖ ≤
      4 * a / r * bpzSoftMassReal a ε w m z := by
  refine bpz_norm_integral_far_le (by positivity) hw0 (fun x hx => ?_) hintz
  have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hz hx)
  have e : 2 * a / (r / 2) = 4 * a / r := by ring
  grind

include ha1

/-- Uniform far bound for the second derivative mass, for roots within `r / 2` of `z₀`.

The integrability of the softened weight at `z` cannot be dropped: without it `bpzSoftMassReal`
is the junk value `0`, while the derivative mass of the far part may be nonzero. For
`‖z − z₀‖ ≤ 1` and `0 ≤ ε ≤ 1` it follows from `bpzSoft_integrable_near`. -/
theorem norm_bpzSoftMassDeriv2_far_le (hw0 : ∀ x, 0 ≤ w x) (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv2 a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z‖ ≤
      4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 * bpzSoftMassReal a ε w m z := by
  refine bpz_norm_integral_far_le (by positivity) hw0 (fun x hx => ?_) hintz
  have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
    (bpzSoft_half_le_norm_sub hz hx)
  have e : (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 =
      4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 := by ring
  grind

omit ha ha1 hz hr

/-- The rational function of the Ward identity (same as in GCutoff, defined here independently). -/
def bpzGfun (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

include hx in
/-- Real derivative of `x ↦ ‖x − c‖ ^ p` away from `c`. -/
theorem bpz_hasFDerivAt_norm_sub_rpow :
    HasFDerivAt (fun y => ‖y - c‖ ^ p)
      ((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) x := by
  have hn  := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [show (fun y  => ‖y - c‖ ^ p) = fun y => (‖y - c‖ ^ 2) ^ (p / 2) by
      funext y
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      ring_nf]
  refine ((show HasFDerivAt (fun y  => ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x by exact ((hasStrictFDerivAt_norm_sq _).hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const c)).rpow_const  (Or.inl (by positivity))).congr_fderiv ?_
  rw [show (‖x - c‖ ^ 2) ^ (p / 2 - 1) = ‖x - c‖ ^ (p - 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      ring_nf]
  ext h
  grind [smul_eq_mul]

/-- `(Re u − i Im u) · u = ‖u‖²`, i.e. `conj u · u = ‖u‖²`. -/
theorem bpz_conj_mul_self (u : ℂ) :
    (u.re - Complex.I * u.im) * u = (‖u‖ ^ 2 : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · simp
  · simp
    ring

include hx in
/-- The Wirtinger combination of the derivative of `x ↦ ‖x − c‖ ^ p` is
`(p / 2) ‖x − c‖ ^ p / (x − c)`. -/
theorem bpz_wirtinger_norm_sub_rpow :
    ( ((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) 1  - Complex.I *
       ((p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)) Complex.I ) / 2 =
      (p / 2 * ‖x - c‖ ^ p : ℝ) / (x - c) := by
  have hu  := sub_ne_zero.mpr hx
  simp only [smul_apply, smul_eq_mul, bpzSoft_innerSL_apply, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  rw [show ‖x - c‖ ^ p = ‖x - c‖ ^ (p - 2) * ‖x - c‖ ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hu)]
      simp, eq_div_iff hu]
  have key := bpz_conj_mul_self (x - c)
  push_cast at key ⊢
  grind

/-- The Wirtinger combination `(L 1 − i L i) / 2` of a real-linear functional on `ℂ`. -/
def bpzWirt (L : ℂ →L[ℝ] ℝ) : ℂ := ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2

/-- The Wirtinger combination is additive. -/
theorem bpzWirt_add (L M : ℂ →L[ℝ] ℝ) : bpzWirt (L + M) = bpzWirt L + bpzWirt M := by
  unfold bpzWirt
  simp only [add_apply]
  push_cast
  ring

/-- The Wirtinger combination is homogeneous for real scalars. -/
theorem bpzWirt_smul (L : ℂ →L[ℝ] ℝ) : bpzWirt (a • L) = a * bpzWirt L := by
  unfold bpzWirt
  simp only [smul_apply, smul_eq_mul]
  push_cast
  ring

include hx in
/-- The operator norm of the derivative of `y ↦ ‖y − c‖ ^ p`. -/
theorem bpz_norm_normSubRpowDeriv :
    ‖(p * ‖x - c‖ ^ (p - 2)) • innerSL ℝ (x - c)‖ = |p| * ‖x - c‖ ^ p / ‖x - c‖ := by
  have hn  := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_sub hn, Real.rpow_two]
  field_simp

/-- The Wirtinger combination of the derivative of a product of three factors. -/
theorem bpzWirt_triple (c : ℝ) (D₁ D₂ D₃ : ℂ →L[ℝ] ℝ) :
    bpzWirt ((a * b) • D₃ + c • (a • D₂ + b • D₁)) =
      (a * b : ℝ) * bpzWirt D₃ + c * (a * bpzWirt D₂ + b * bpzWirt D₁) := by
  grind [bpzWirt_add, bpzWirt_smul]

/-- The norm of the derivative of a product of three factors. -/
theorem bpz_norm_triple {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {D₁ D₂ D₃ : ℂ →L[ℝ] ℝ} :
    ‖(a * b) • D₃ + c • (a • D₂ + b • D₁)‖ ≤ a * b * ‖D₃‖ + c * (a * ‖D₂‖ + b * ‖D₁‖) := by
  have e2 : ‖a • D₂ + b • D₁‖ ≤ a * ‖D₂‖ + b * ‖D₁‖ := by
    refine (norm_add_le ..).trans ?_
    simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  refine (norm_add_le ..).trans ?_
  rw [show ‖(a * b) • D₃‖ = a * b * ‖D₃‖ by grind [norm_smul, Real.norm_of_nonneg, mul_nonneg], norm_smul, Real.norm_of_nonneg hc]
  gcongr

/-- The derivative of `k̃`, its Wirtinger form and a bound. -/
theorem bpz_tildeWeight_hasFDerivAt {χ : ℝ} (hx : x ∈ bpzRegular z) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (bpzTildeWeight γ χ α₁ α₂ z) L x ∧
      ( L 1  - Complex.I *  L Complex.I ) / 2 =
         bpzTildeWeight γ χ α₁ α₂ z x  *
          ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1)) ∧
      ‖L‖ ≤ bpzTildeWeight γ χ α₁ α₂ z x *
        (|γ * χ| / ‖x - z‖ + |γ * α₁| / ‖x‖ + |γ * α₂| / ‖x - 1‖) := by
  obtain ⟨h0, h1, hz⟩ := hx
  have hB := bpz_hasFDerivAt_norm_sub_rpow (-(γ * α₁)) h0
  simp only [sub_zero] at hB
  have wA := bpz_wirtinger_norm_sub_rpow (γ * χ) hz
  have wB := bpz_wirtinger_norm_sub_rpow (-(γ * α₁)) h0
  have wC := bpz_wirtinger_norm_sub_rpow (-(γ * α₂)) h1
  simp only [sub_zero] at wB
  have nB := bpz_norm_normSubRpowDeriv (-(γ * α₁)) h0
  have nC := bpz_norm_normSubRpowDeriv (-(γ * α₂)) h1
  simp only [sub_zero, abs_neg] at nB
  simp only [abs_neg] at nC
  refine ⟨(‖x - z‖ ^ (γ * χ) * ‖x‖ ^ (-(γ * α₁))) •
       (-(γ * α₂) * ‖x - 1‖ ^ (-(γ * α₂) - 2)) • innerSL ℝ (x - 1)  +
    ‖x - 1‖ ^ (-(γ * α₂)) • (‖x - z‖ ^ (γ * χ) •
       (-(γ * α₁) * ‖x‖ ^ (-(γ * α₁) - 2)) • innerSL ℝ x  +
      ‖x‖ ^ (-(γ * α₁)) •  (γ * χ * ‖x - z‖ ^ (γ * χ - 2)) • innerSL ℝ (x - z) ), ((bpz_hasFDerivAt_norm_sub_rpow _ hz).mul hB).mul (bpz_hasFDerivAt_norm_sub_rpow _ h1), ?_, ?_⟩
  · show bpzWirt _ = _
    rw [bpzWirt_triple]
    change bpzWirt _ = _ at wA wB wC
    rw [wA, wB, wC]
    unfold bpzTildeWeight
    push_cast
    ring
  · refine (bpz_norm_triple (by positivity) (by positivity) (by positivity)).trans ?_
    rw [bpz_norm_normSubRpowDeriv _ hz, nB, nC]
    unfold bpzTildeWeight
    grind

/-- The four directional derivatives of `Re g · k̃` and `Im g · k̃` combine, by the product rule,
into `k̃ g' + g (L 1 − i L i) / 2`. -/
theorem bpz_wirt_product_alg (d g : ℂ) (t L1 LI : ℝ) :
    ((g.re * L1 + t * (1 * d).re : ℝ) + Complex.I * (g.im * L1 + t * (1 * d).im : ℝ) -
      Complex.I * (g.re * LI + t * (Complex.I * d).re : ℝ) +
      (g.im * LI + t * (Complex.I * d).im : ℝ)) / 2 =
    t * d + g * ((L1 - Complex.I * LI) / 2) := by
  apply Complex.ext <;> simp <;> ring

/-- The coefficient identity, for abstract complex coefficients `a b c`. -/
theorem bpz_g_coefficients_alg {a b : ℂ} (h0 : x ≠ 0) (h1 : x - 1 ≠ 0) (hz : x - z ≠ 0) (hzx : z - x ≠ 0) :
     -1 + z * (z - 1) / (z - x) ^ 2  + x * (x - 1) / (z - x) *
        (a / (x - z) - b / x - c / (x - 1)) =
       -1 - a + b + c  + (a * (2 * z - 1) - b * (z - 1) - c * z) / (z - x) +
        (1 - a) * (z * (z - 1)) / (z - x) ^ 2 := by
  grind

/-- The complex combination of the limit kernels. -/
theorem bpz_kern_wirtinger {w : ℂ} (hw : w ≠ 0) :
    ( bpzKern 1 w  - Complex.I *  bpzKern Complex.I w ) / 2 = -1 / (2 * w) := by
  have hn : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
  have key := bpz_conj_mul_self w
  unfold bpzKern
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  push_cast at key ⊢
  grind

/-- The combination of the four real products `Re D · k₁`, `Im D · k₁`, `Re D · k₂`, `Im D · k₂`
is `D (k₁ − i k₂) / 2`. -/
theorem bpz_wirt_kern_alg (D : ℂ) (k₁ k₂ : ℝ) :
    ((D.re * k₁ : ℝ) + Complex.I * (D.im * k₁ : ℝ) -
        Complex.I * (D.re * k₂ : ℝ) + (D.im * k₂ : ℝ)) / 2 =
      D * ((k₁ - Complex.I * k₂) / 2) := by
  apply Complex.ext <;> simp <;> ring

/-- The difference quotient of `g`. -/
theorem bpz_g_diff_quot {y : ℂ} (hxy : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    (bpzGfun z x - bpzGfun z y) / (x - y) = -1 + z * (z - 1) / ((z - x) * (z - y)) := by
  unfold bpzGfun
  grind

/-- The translated radial disk has its exact integrable power, uniformly before the radius. -/
theorem planar_radial_ball_bound (ha : -2 < a) :
    ∃ C , 0 < C ∧ ∀ z : ℂ, ∀ ρ , 0 < ρ →
       ∫⁻ x  in Metric.ball z ρ, ENNReal.ofReal (‖x - z‖ ^ a)  ≤ ENNReal.ofReal (C * ρ ^ (a + 2)) := by
  let J  := ∫⁻ x : ℂ in Metric.ball 0 1, ENNReal.ofReal (‖x‖ ^ a)
  have hJ : J < ⊤ := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      (hasFiniteIntegral_iff_norm _).mp ((integrableOn_norm_rpow_ball_iff a 1 zero_lt_one).mpr ha).hasFiniteIntegral
  refine ⟨J.toReal + 1, by positivity, ?_⟩
  intro z ρ hρ
  simp_rw [norm_sub_rev ..]
  rw [show (∫⁻ v in Metric.ball z ρ, ENNReal.ofReal _) = ∫⁻ v in Metric.ball (0 : ℂ) ρ, ENNReal.ofReal (‖v‖ ^ a) by
      let f  := (Metric.ball z ρ).indicator (fun v => ENNReal.ofReal (‖z - v‖ ^ a))
      have hf : Measurable f := (ENNReal.measurable_ofReal.comp
        (by fun_prop)).indicator measurableSet_ball
      have hcomp : (fun x : ℂ => f (x + z)) =
          (Metric.ball (0 : ℂ) ρ).indicator (fun x => ENNReal.ofReal (‖x‖ ^ a)) := by
        funext x
        have hsub : z - (x + z) = -x := by abel
        have hmem : x + z ∈ Metric.ball z ρ ↔ x ∈ Metric.ball (0 : ℂ) ρ := by
          simp
        grind [Set.indicator_of_mem, norm_neg, Set.indicator_of_notMem]
      have h := (measurePreserving_add_right volume z).lintegral_comp hf
      rw [show (fun x : ℂ => f _) = _ from hcomp] at h
      simp_all [f, lintegral_indicator measurableSet_ball], show (∫⁻ x : ℂ in (Metric.ball 0 ρ), ENNReal.ofReal _) = ENNReal.ofReal _ * ∫⁻ x : ℂ in (Metric.ball 0 1), ENNReal.ofReal _ by
      let F : ℂ → ℝ≥0∞ := ((Metric.ball 0 ρ)).indicator (fun x => ENNReal.ofReal (‖x‖ ^ a))
      have hf : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)).indicator measurableSet_ball
      have hcomp : (fun x  => F (ρ • x)) =
          fun x : ℂ => ENNReal.ofReal (ρ ^ a) * ((Metric.ball 0 1)).indicator (fun y => ENNReal.ofReal (‖y‖ ^ a)) x := by
        funext x
        have hn : ‖ρ • x‖ = ρ * ‖x‖ := by simp [abs_of_pos hρ]
        have hm : ρ • x ∈ (Metric.ball (0 : ℂ) ρ) ↔ x ∈ (Metric.ball (0 : ℂ) 1) := by
          simp only [Metric.mem_ball, dist_zero_right, hn]
          simp_all
        grind [Set.indicator_of_mem, Real.mul_rpow, ENNReal.ofReal_mul, Real.rpow_nonneg, Set.indicator_of_notMem]
      have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hρ.ne'
      have hchange := lintegral_map (μ := (volume : Measure ℂ)) hf (measurable_const_smul ρ)
      rw [hmap, lintegral_smul_measure, Complex.finrank_real_complex, abs_of_pos (by positivity)] at hchange
      change ENNReal.ofReal _ * (∫⁻ x, _) = _ at hchange
      rw [hcomp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_ball] at hchange
      calc
        _ = ENNReal.ofReal _ * (ENNReal.ofReal _ * ∫⁻ x, F x) := by rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal ((ρ ^ 2)⁻¹) = 1 by simp [← ENNReal.ofReal_mul (sq_nonneg ρ), mul_inv_cancel₀ (pow_ne_zero _ hρ.ne')], one_mul, lintegral_indicator measurableSet_ball]
        _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal (ρ ^ a) * ∫⁻ x in (Metric.ball (0 : ℂ) 1), ENNReal.ofReal (‖x‖ ^ a)) := by
          simp [F, lintegral_indicator measurableSet_ball, hchange]
        _ = _ := by rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ a) = ENNReal.ofReal (ρ ^ (a + 2)) by
                        rw [← ENNReal.ofReal_mul (sq_nonneg ρ), ← Real.rpow_natCast, ← Real.rpow_add hρ]
                        ring_nf]]
  have hj : J ≤ ENNReal.ofReal (J.toReal + 1) := (ENNReal.ofReal_toReal hJ.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact (mul_le_mul' le_rfl hj).trans_eq (by grind [ENNReal.ofReal_mul, Real.rpow_nonneg, mul_comm])

include hγ hγ₂ hX

/-- Localized freezing, with the constant uniform over centers in a compact set (used in
[KRV, §9.2]). It implies the unbounded form [KRV, (freezingannulus)]. -/
theorem freezing_annulus_negative_moment_local {α : ℝ} (R : ℝ) {K : Set ℂ} (hK : IsCompact K) (hGMC : IsGMCOf P X γ M) (hR : 0 < R) (hα : Q γ < α) (hp : 0 < p) (hthreshold : α - Q γ < γ * p) :
    ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧
      ∀ z ∈ K, ∀ ε , 0 < ε → ε < ε₀ →
         ∫⁻ ω, ENNReal.rpow (freezingAnnulusMassLocal γ α (M ω) z ε R) (-p) ∂P  ≤
          ENNReal.ofReal (C * ε ^ ((α - Q γ) ^ 2 / 2)) := by
  let a  := (α - Q γ) / γ
  let b  := p - a
  have ha  := div_pos (sub_pos.mpr hα) hγ
  have hb  := sub_pos.mpr ((div_lt_iff₀ hγ).mpr (by linarith) : a < p)
  have hγα : 0 < γ * α := mul_pos hγ ((show 0 < Q γ by
      unfold Q
      positivity).trans hα)
  let t  := min (R / 2) (1 / 8)
  have htR : t ≤ _ := min_le_left _ _
  have ht8 : t ≤ _ := min_le_right _ _
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let L  := B + 1
  have hK' : IsCompact (Metric.closedBall 0 L : Set ℂ) := isCompact_closedBall _ _
  have hbulk : 0 < 4 / γ ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hγ)
  obtain ⟨Ca, hCa, hMa⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hGMC ((neg_nonpos.mpr ha.le).trans_lt hbulk) hK'
  obtain ⟨Cb, hCb, hMb⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ₂ hGMC ((neg_nonpos.mpr hb.le).trans_lt hbulk) hK'
  let ξa  := γ * Q γ * (-a) - γ ^ 2 * (-a) ^ 2 / 2
  let ξb  := γ * Q γ * (-b) - γ ^ 2 * (-b) ^ 2 / 2
  let k  := Real.exp (γ ^ 2 *
    max 0 (Real.log (1 / (t / 2)) + gmcCircleChartRemainder L) / 2 *
      ((a + b) ^ 2 + a + b))
  let C  := 4 ^ (γ * α * a) * (2 * t) ^ (γ * α * b) * k *
    Ca * (1 / 2) ^ ξa * Cb * (t / 8) ^ ξb
  refine ⟨C, t / 32, by positivity, by positivity, ?_⟩
  intro z hz ε hε hεt
  let u  := z + (3 * ε : ℝ)
  let v  := z + t
  have hun : ‖u‖ ≤ B + 3 * ε := by
    grind [norm_add_le, Complex.norm_real, Real.norm_eq_abs]
  have hvn : ‖v‖ ≤ B + t := by
    grind [norm_add_le, Complex.norm_real, Real.norm_eq_abs]
  have hlowerA ω : ENNReal.ofReal ((4 * ε) ^ (-(γ * α))) *
      M ω (Metric.ball u (ε / 2)) ≤ freezingAnnulusMassLocal γ α (M ω) z ε R := by
    apply freezing_retained_lower_bound (by
        intro x hx
        obtain ⟨hl, hu⟩ := retained_disk_radial_bounds (by positivity) hx
        grind)
    intro x hx
    obtain ⟨hl, hu⟩ := retained_disk_radial_bounds (by positivity) hx
    apply Real.rpow_le_rpow_of_nonpos <;> grind
  have hlowerB ω : ENNReal.ofReal ((2 * t) ^ (-(γ * α))) *
      M ω (Metric.ball v (t / 8)) ≤ freezingAnnulusMassLocal γ α (M ω) z ε R := by
    apply freezing_retained_lower_bound (show Metric.ball (z + t) (t / 8) ⊆ {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R} by
        intro x hx
        obtain ⟨hl, hu⟩ := retained_disk_radial_bounds (by positivity) hx
        grind)
    intro x hx
    obtain ⟨hl, hu⟩ := retained_disk_radial_bounds (lt_min (by positivity) (by norm_num)).le hx
    apply Real.rpow_le_rpow_of_nonpos <;> grind
  have hfinite ω D : M ω D ≠ ⊤ := by
    let _ := hGMC.1 ω
    exact measure_ne_top _ _
  have halloc := retained_moment_allocation ha.le hb.le P (fun ω => hfinite ω _) (fun ω => hfinite ω _) (by positivity) (by positivity) hlowerA hlowerB
  rw [show a + b = p by ring, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), show (-(γ * α)) * (-a) = γ * α * a by ring, show (-(γ * α)) * (-b) = γ * α * b by ring]
    at halloc
  convert ((halloc.trans (mul_le_mul' le_rfl (joint_retained_annuli_inverse_bound u P v _ γ (show ε / 2 + t / 8 + t / 2 ≤ ‖(z + ((3 * ε : ℝ) : ℂ)) - (z + (t : ℂ))‖ by
      rw [show  z + (3 * ε : ℝ)  - (z + t) = (3 * ε - t : ℝ) by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith) ha.le hb.le hX hγ hγ₂ hGMC L (by positivity) (by positivity) (by linarith) (by linarith) (by positivity) (by positivity) (by linarith) (by linarith)))).trans (mul_le_mul' le_rfl
(mul_le_mul' (mul_le_mul' le_rfl (hMa u (by
                          change _ ≤ L
                          rw [dist_zero_right]
                          linarith) _ (by positivity) (by linarith)).2) (hMb v (by
                               change _ ≤ L
                               rw [dist_zero_right]
                               linarith) _ (by positivity) (by linarith)).2))) using 1
  change _ =
    _ *
      (ENNReal.ofReal k * ENNReal.ofReal (Ca * _ ^ ξa) *
        ENNReal.ofReal (Cb * _ ^ ξb))
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), show ((4 * ε) ^ (γ * α * a) * (2 * t) ^ (γ * α * b)) * k *
        (Ca * (ε / 2) ^ ξa) * (Cb * (t / 8) ^ ξb) =
      C * ε ^ ((α - Q γ) ^ 2 / 2) by
      rw [show ε / 2 = ε * (1 / 2) by ring,
        Real.mul_rpow (by positivity) hε.le,
        Real.mul_rpow hε.le (by positivity), ← show γ * α * a + ξa = (α - Q γ) ^ 2 / 2 by
          dsimp only [ξa, a]
          field_simp
          ring, Real.rpow_add hε]
      ring]

include hα₁ hreflect hs

omit hγ₂ hX in
/-- The reflected supercritical charge satisfies the full freezing-order threshold. -/
theorem reflected_freezing_margins :
    Q γ < α₁ + γ / 2 ∧
      0 < (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1 ∧
      α₁ + γ / 2 - Q γ <
        γ * ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) := by
  have hp : 0 < (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ :=
    div_pos (by linarith) hγ
  have he : γ * ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1) =
       α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ  + γ := by
    field_simp
  grind

/-- The actual local estimate needed for the buffer and the small-maximum error. -/
theorem reflected_freezing_local_input (hM : IsGMCOf P X γ M) :
    ∃ C ε₀ , 0 < C ∧ 0 < ε₀ ∧ ∀ ε , 0 < ε → ε < ε₀ →
       ∫⁻ ω,  freezingAnnulusMassLocal γ (α₁ + γ / 2) (M ω) 0 ε (1 / 2)  ^
        (-((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ + 1)) ∂P  ≤
      ENNReal.ofReal (C * ε ^ ((α₁ + γ / 2 - Q γ) ^ 2 / 2)) := by
  obtain ⟨hα, hp, ht⟩ := reflected_freezing_margins hγ hα₁ hreflect hs
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := freezing_annulus_negative_moment_local _ hγ hγ₂ hX (1 / 2) isCompact_singleton hM (by norm_num) hα hp ht
  exact ⟨C, ε₀, hC, hε₀, hb 0 (mem_singleton 0)⟩

end DOZZ.Proofs
