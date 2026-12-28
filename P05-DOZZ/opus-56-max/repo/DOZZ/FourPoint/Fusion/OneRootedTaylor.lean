module

public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.BPZ.SoftLimitC
public import DOZZ.FourPoint.BPZ.MomentLimitA
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.SoftUniform
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.Hypergeom.ODE.ConnectionEulerTransform
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
import DOZZ.FourPoint.Fusion.ScaledLocalMixedRooting
import DOZZ.FourPoint.Fusion.ScaledTimeConvergence
public import DOZZ.FourPoint.Fusion.DifferenceKernel
public import DOZZ.FourPoint.Fusion.MixedSpatialSplit
public import DOZZ.FourPoint.Fusion.ScaledFactor
public import DOZZ.Hypergeom.ODE.PathLift
public import DOZZ.Hypergeom.Planar.WirtingerIntegral
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.FourPoint.Fusion.LocalSpatialBound
import DOZZ.FourPoint.Fusion.RootOnlyConvergence
import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
import Mathlib.Analysis.Complex.Basic
public import DOZZ.FourPoint.Fusion.ExteriorExpectation
public import DOZZ.FourPoint.Fusion.ExteriorMixedExpectation

@[expose] public noncomputable section

section

open MeasureTheory

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- The Wirtinger functional `L ↦ (L 1 − i L i)/2` as a continuous real-linear map. -/
def bpzWirtL : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I))

/-- The Wirtinger functional evaluated at `L`. -/
theorem bpzWirtL_apply (L : ℂ →L[ℝ] ℝ) :
    bpzWirtL L = ( L 1  - Complex.I *  L Complex.I ) / 2 := by
  simp [bpzWirtL]
  ring

/-- Evaluation of a real bilinear form at a pair of vectors, as a continuous linear functional on
the space of bilinear forms. -/
def bpzEvalBilin (h k : ℂ) : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ k).comp (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) h)

/-- The evaluation functional `bpzEvalBilin h k` evaluates a bilinear form at `(h, k)`. -/
theorem bpzEvalBilin_apply (h k : ℂ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : bpzEvalBilin h k B = B h k :=
  rfl

/-- The second Wirtinger functional on real bilinear forms. -/
def bpzWirt2L : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (1 / 4 : ℝ) • (Complex.ofRealCLM.comp (bpzEvalBilin 1 1) -
    Complex.I • Complex.ofRealCLM.comp (bpzEvalBilin 1 Complex.I) -
    Complex.I • Complex.ofRealCLM.comp (bpzEvalBilin Complex.I 1) -
    Complex.ofRealCLM.comp (bpzEvalBilin Complex.I Complex.I))

/-- The second Wirtinger functional evaluated at `B`. -/
theorem bpzWirt2L_apply (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    bpzWirt2L B = ( B 1 1  - Complex.I *  B 1 Complex.I  -
      Complex.I *  B Complex.I 1  -  B Complex.I Complex.I ) / 4 := by
  simp [bpzWirt2L, bpzEvalBilin_apply]
  ring

/-- On the rank-one form `(h, k) ↦ L h * L k` the second Wirtinger functional is the square of
the first. -/
theorem bpzWirt2L_smulRight (L : ℂ →L[ℝ] ℝ) : bpzWirt2L (L.smulRight L) = bpzWirtL L ^ 2 := by
  rw [bpzWirt2L_apply, bpzWirtL_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  push_cast
  grind [Complex.I_sq]

/-- `|u|^{2a} = ‖u‖^{2a}`, with `|u|` the complex modulus written through `normSq`. -/
theorem bpz_normSq_rpow_eq (a : ℝ) (u : ℂ) : Complex.normSq u ^ a = ‖u‖ ^ (2 * a) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  rfl

/-- Off the root, the modulus of the meromorphic integrand is the weight times a power of the
distance to the root. -/
theorem bpz_norm_div_root_pow (a : ℝ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) {x z : ℂ} (hxz : x ≠ z) :
    ‖(Complex.normSq (x - z) ^ a * w : ℝ) / (z - x) ^ n‖ =
      w * ‖x - z‖ ^ (2 * a - n) := by
  rw [norm_div, norm_pow, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Complex.normSq_nonneg _) a) hw),
    bpz_normSq_rpow_eq, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_natCast]
  field_simp

/-- The meromorphic integrand is measurable. -/
theorem bpz_measurable_div_root_pow (a : ℝ) {w : ℂ → ℝ} (hw : Measurable w) (z : ℂ) (n : ℕ) :
    Measurable  fun x  => (Complex.normSq (x - z) ^ a * w x : ℝ) / (z - x) ^ n  := by
  fun_prop

/-- For `0 < a ≤ 1` and a measure without an atom at the root `z`, the first-derivative integrand
at `ε = 0` is integrable as soon as `w(x) |x − z|^{2a−1}` is. -/
theorem bpz_integrable_softDeriv_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m) :
    Integrable (fun x => w x • bpzSoftDeriv a 0 x z) m := by
  refine Integrable.mono' (hint.const_mul (2 * a))
    (hw.aestronglyMeasurable.smul  bpzSoftDeriv_aestronglyMeasurable ) ?_
  filter_upwards [bpz_ae_ne_of_atom hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (hw0 x)).trans_eq (by ring)

/-- For `0 < a ≤ 1` and a measure without an atom at the root `z`, the second-derivative
integrand at `ε = 0` is integrable as soon as `w(x) |x − z|^{2a−2}` is. (Its statement involves
the local instance shortcuts for the space of bilinear forms.) -/
theorem bpz_integrable_softDeriv2_zero {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m) :
    Integrable (fun x => w x • bpzSoftDeriv2 a 0 x z) m := by
  refine Integrable.mono' (hint.const_mul (4 * a * (1 - a) + 2 * a))
    (hw.aestronglyMeasurable.smul  bpzSoftDeriv2_aestronglyMeasurable ) ?_
  filter_upwards [bpz_ae_ne_of_atom hz] with x hx
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (hw0 x)).trans_eq (by ring)

end DOZZ.Proofs

end

open MeasureTheory Filter Topology Set ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {φ : ℝ → ℝ} (E : ℂ → ℂ) {Ω : Type*} [MeasurableSpace Ω] {ψ : ℝ → ℝ} {P : Measure Ω}
  {a : ℂ} {X : Ω → Distr} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1)) {γ : ℝ} (p : ℝ)
  (hψ : ContDiffOn ℝ 2 ψ (Ioo (-1) 1)) {M : Ω → Measure ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) {C : ℝ}
  (A₀ : ℝ) (hX : IsEquatorGFF P X) (α₁ : ℝ) {κ : ℝ} (ρ α₂ : ℝ) (hC : 0 ≤ C) (α₃ : ℝ) {u : ℝ}
  (hM : IsGMCOf P X γ M) (hκ : κ < 2) {A : ℂ} (hα₂ : α₂ < Q γ) (hu0 : 0 < u) (hα₃ : α₃ < Q γ)
  (hE : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 → ‖E z‖ ≤ C) (hu1 : u < 1)

include hφ

/-- First and second derivatives of a `C²` function on `(-1, 1)` at interior points. -/
theorem bpzEP_hasDerivAt (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt φ (deriv φ u) u ∧ HasDerivAt (deriv φ) (deriv (deriv φ) u) u := by
  have hmem  := isOpen_Ioo.mem_nhds hu
  have h1  :=
    (hφ.differentiableOn (by norm_num)).differentiableAt hmem
  have hd : ContDiffOn ℝ 1 (deriv φ) _ :=
    hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2  :=
    (hd.differentiableOn (by norm_num)).differentiableAt hmem
  exact ⟨h1.hasDerivAt, h2.hasDerivAt⟩

/-- Continuity of `φ`, `φ'` and `φ''` on `(-1, 1)`. -/
theorem bpzEP_continuousOn :
    ContinuousOn φ (Ioo (-1) 1) ∧ ContinuousOn (deriv φ) (Ioo (-1) 1) ∧
      ContinuousOn (deriv (deriv φ)) (Ioo (-1) 1) := by
  have hd : ContDiffOn ℝ 1 (deriv φ) _ :=
    hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdd : ContDiffOn ℝ 0 (deriv (deriv φ)) _ :=
    hd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ⟨hφ.continuousOn, hd.continuousOn, hdd.continuousOn⟩

include hψ hu0 hu1

/-- The first derivative of the profile. -/
theorem bpzEP_hasDerivAt_profile :
    HasDerivAt (fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v)))
      (A₀ * (deriv φ u + ρ * (κ * u ^ (κ - 1) * ψ u + u ^ κ * deriv ψ u))) u := by
  have hu : u ∈ Ioo (-1) 1 := ⟨by linarith, hu1⟩
  exact  ((bpzEP_hasDerivAt hφ hu).1.add (((Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).mul (bpzEP_hasDerivAt hψ hu).1).const_mul ρ)).const_mul A₀

/-- The second derivative of the profile. -/
theorem bpzEP_hasDerivAt_profile' :
    HasDerivAt (fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
      (A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u))) u := by
  have hu : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hu1⟩
  obtain ⟨hψ1, hψ2⟩ := bpzEP_hasDerivAt hψ hu
  have hφ2 := (bpzEP_hasDerivAt hφ hu).2
  have hp : HasDerivAt _ (κ * _) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
  have hp1 : HasDerivAt _ (_ * u ^ (κ - 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
  have h := (hφ2.add ((((hp1.const_mul κ).mul hψ1).add (hp.mul hψ2)).const_mul ρ)).const_mul A₀
  refine h.congr_deriv ?_
  ring_nf

omit hu0 hu1

/-- The profile tends to `A₀ φ(0)` at `0⁺` (for `κ > 0`). -/
theorem bpzEP_tendsto_profile (hκ : 0 < κ) :
    Tendsto (fun v => A₀ * (φ v + ρ * (v ^ κ * ψ v))) (𝓝[>] 0) (𝓝 (A₀ * φ 0)) := by
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hφc : Tendsto φ (𝓝[>] 0) _ :=
    ((bpzEP_continuousOn hφ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
  have hψc : Tendsto ψ (𝓝[>] 0) _ :=
    ((bpzEP_continuousOn hψ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun v : ℝ => v ^ κ) (𝓝[>] 0) _ :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hκ
  have h :=  (hφc.add ((hpow.mul hψc).const_mul ρ)).const_mul A₀ 
  grind

/-- The first derivative of the profile tends to `A₀ φ'(0)` at `0⁺` (for `κ > 1`). -/
theorem bpzEP_tendsto_profile' (hκ : 1 < κ) :
    Tendsto (fun v => A₀ * (deriv φ v + ρ * (κ * v ^ (κ - 1) * ψ v + v ^ κ * deriv ψ v)))
      (𝓝[>] 0) (𝓝 (A₀ * deriv φ 0)) := by
  have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hid : Tendsto (fun v : ℝ => v) (𝓝[>] (0 : ℝ)) _ := tendsto_id.mono_left
    nhdsWithin_le_nhds
  have hpow  :=
    hid.rpow_const_nhds_zero (by linarith)
  have hpow1 : Tendsto (fun v  => v ^ (κ - 1)) _ _ :=
    hid.rpow_const_nhds_zero (by linarith)
  have h :=  ((((bpzEP_continuousOn hφ).2.1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds).add ((((hpow1.const_mul κ).mul (((bpzEP_continuousOn hψ).1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds)).add (hpow.mul (((bpzEP_continuousOn hψ).2.1.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds))).const_mul ρ)).const_mul
    A₀ 
  grind

/-- The second derivative of the profile is integrable on `(0, t]` (for `κ > 1`, `t < 1`). -/
theorem bpzEP_integrableOn_profile'' (hκ : 1 < κ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IntegrableOn (fun u => A₀ * (deriv (deriv φ) u + ρ * (κ * (κ - 1) * u ^ (κ - 2) * ψ u +
        2 * (κ * u ^ (κ - 1) * deriv ψ u) + u ^ κ * deriv (deriv ψ) u))) (Ioc 0 t) := by
  have hK : Icc (0 : ℝ) t ⊆ Ioo (-1) 1 := fun x hx => ⟨by grind, by grind⟩
  obtain ⟨hψc, hψ'c, hψ''c⟩ := bpzEP_continuousOn hψ
  have hpowc1 : ContinuousOn _ (Icc 0 t) := fun x _ =>
    (Real.continuousAt_rpow_const x (κ - 1) (Or.inr (by linarith))).continuousWithinAt
  have hpowc : ContinuousOn _ (Icc 0 t) := fun x _ =>
    (Real.continuousAt_rpow_const x κ (Or.inr (by linarith))).continuousWithinAt
  have hsum := ((((bpzEP_continuousOn hφ).2.2.mono hK).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).add ((((show IntegrableOn (fun u => κ * (κ - 1) * u ^ (κ - 2) * ψ u) _ by
      rw [show (fun u => κ * (κ - 1) * u ^ (κ - 2) * ψ u) =
          fun u => κ * (κ - 1) * (u ^ (κ - 2) * ψ u) by grind]
      exact ((show IntegrableOn (fun u  => u ^ (κ - 2)) _ by
       rw [integrableOn_Ioc_iff_integrableOn_Ioo]
       exact (intervalIntegral.integrableOn_Ioo_rpow_iff ht0).mpr (by linarith)).mul_continuousOn_of_subset (hψc.mono hK) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self).const_mul _).add (((((hpowc1.const_smul κ).mul (hψ'c.mono hK)).const_smul (2 : ℝ)).integrableOn_compact
                                     isCompact_Icc).mono_set Ioc_subset_Icc_self)).add (((hpowc.mul (hψ''c.mono hK)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).const_mul ρ)
  exact hsum.const_mul A₀

omit hψ

include hκ

/-- The Taylor remainder `φ(t) - φ(0) - φ'(0) t` is `o(t^κ)` at `0⁺` for `κ < 2`. -/
theorem bpzEP_tendsto_taylor :
    Tendsto (fun t => (φ t - φ 0 - deriv φ 0 * t) / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
  have hK : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun x hx =>
    ⟨by grind, by grind⟩
  obtain ⟨-, hφ'c, hφ''c⟩ := bpzEP_continuousOn hφ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ''c.mono hK)
  have hC0  := (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩)
  -- `|φ'(s) - φ'(0)| ≤ C s` on `[0, 1/2]`
  have h1  := norm_image_sub_le_of_norm_deriv_le_segment' 
                                                                             (fun x hx => ((bpzEP_hasDerivAt hφ (hK hx)).2).hasDerivWithinAt) fun x hx => hC x (Ico_subset_Icc_self hx)
  -- `|φ(t) - φ(0) - φ'(0) t| ≤ C t²` on `[0, 1/2]`
  have h2 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖φ t - φ 0 - deriv φ 0 * t‖ ≤ C * t * t := by
    intro t ht
    have hseg : ∀ x ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun s => φ s - φ 0 - deriv φ 0 * s)
        (deriv φ x - deriv φ 0) (Icc 0 t) x := by
      intro x hx
      have h := ((bpzEP_hasDerivAt hφ (hK ⟨hx.1, hx.2.trans ht.2⟩)).1.sub_const (φ 0)).sub
        ((hasDerivAt_id' x).const_mul (deriv φ 0))
      convert h.hasDerivWithinAt using 1
      ring
    have hbound : ∀ x ∈ Ico _ t, ‖_ - _‖ ≤ C * t := fun x hx => (h1 x ⟨hx.1, hx.2.le.trans ht.2⟩).trans (by gcongr; grind)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hseg hbound t ⟨ht.1, le_rfl⟩
    grind
  -- squeeze
  have hlim : Tendsto (fun t  => C * t ^ (2 - κ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left
nhdsWithin_le_nhds).rpow_const_nhds_zero (by linarith)).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have htk  := Real.rpow_pos_of_pos ht.1 κ
  rw [norm_div, Real.norm_of_nonneg htk.le, div_le_iff₀ htk]
  exact (h2 t ⟨ht.1.le, ht.2.le⟩).trans_eq (by
          have e : t ^ (2 - κ) * t ^ κ = t * t := by
            simp [← Real.rpow_add ht.1, sq]
          grind)

omit hφ

include hC hE

/-- A bounded exterior spatial expectation gives a quadratic Taylor error, which is little-o
of every power below two. No value at the origin is required. -/
theorem fusion_quadratic_time_error :
    IsComplexLittleOAtZero κ  fun z  => a * z ^ 2 *
       ∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z)   := by
  apply power_bound_littleO (2 - κ) (‖a‖ * C) (1 / 4) (by linarith) (by norm_num)
  intro z hz hz4
  have hb := time_integral_bound 0 (by norm_num) E hC (by norm_num) fun w hw hw4 => by simp_all hz hz4
  simp only [Real.rpow_zero, mul_one, zero_add, div_one] at hb
  rw [norm_mul, norm_mul, norm_pow, show κ + (2 - κ) = (2 : ℝ) by ring, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- A bounded exterior spatial expectation gives a quadratic Taylor error, which is little-o
of every power below two. No value at the origin is required. -/
theorem fusion_mixed_quadratic_time_error :
    IsComplexLittleOAtZero κ  fun z  => a * z * star z *
       ∫ t in Icc 0 1, (1 - t : ℝ) * E (t * z)   := by
  apply power_bound_littleO (2 - κ) (‖a‖ * C) (1 / 4) (by linarith) (by norm_num)
  intro z hz hz4
  have hb := time_integral_bound 0 (by norm_num) E hC (by norm_num) fun w hw hw4 => by simp_all hz hz4
  simp only [Real.rpow_zero, mul_one, zero_add, div_one] at hb
  rw [norm_mul, norm_mul, norm_mul, norm_star, show κ + (2 - κ) = (2 : ℝ) by ring, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

omit hκ hC hE

/-- The planar constant is real in the Taylor-integrability window. -/
theorem fusion_planarGauss_real {k β : ℝ} (hk : 0 < k) (hβ : k < β) (hβ2 : β < 2) (hβlin : β < k + 1) :
    planarGaussConstant k β = (planarGaussConstant k β).re := by
  simp [← planarTaylor_constant_from_discrete_laplacian hk hβ hβ2 hβlin]

/-- The exact Wirtinger integral and elementary time integral determine the pure coefficient. -/
theorem fusion_pure_coefficient {e q E : ℝ} (he : -1 < e) {W : ℂ} (hW : q * (q - 1 : ℝ) * W = ((e + 2) / 2 : ℝ) * ((e + 2) / 2 - 1 : ℝ) * A) :
    (-p * q * (q - 1) : ℝ) *
      ((1 / ((e + 1) * (e + 2)) : ℝ) * (W * E)) =
      (-p / 4 * e / (e + 1) : ℝ) * (A * E) := by
  have h1 : ((e + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : ((e + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast at h1 h2
  calc
    _ = (-p : ℂ) * ((1 / ((e + 1) * (e + 2)) : ℝ) : ℂ) *
        ( (q : ℂ) * (q - 1 : ℝ) * W  * (E : ℂ)) := by push_cast; ring
    _ = _ := by rw [hW]; push_cast; grind

include hγ hγ2 hX hM in
/-- The limiting moving inverse expectation is exactly the moment in
`gammaHalfRootedCoefficient`. -/
theorem fusion_local_inverse_coefficient_eq {s : ℝ} :
     ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P  =
      ∫⁻ ω, gammaHalfRootedMass γ α₁ α₂ α₃ M ω ^ s ∂P := by
  apply lintegral_congr_ae
  filter_upwards [fusionMovingMass_eq_rooted_ae hX hγ hγ2 hM α₁ α₂ α₃ 1 0] with ω hω
  simp_all [gammaHalfRootedMass]

theorem fusion_mixed_coefficient {e q E J : ℝ} (he : -1 < e) (hJ : (q ^ 2 * J : ℝ) = (((e + 2) / 2) ^ 2 : ℝ) * A) :
    (-2 * p * q ^ 2 : ℝ) *
      ((1 / ((e + 1) * (e + 2)) : ℝ) * (J * E)) =
      (-p / 2 * (e + 2) / (e + 1) : ℝ) * (A * E) := by
  have h1 : ((e + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : ((e + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast at h1 h2
  calc
    _ = (-2 * p : ℂ) * ((1 / ((e + 1) * (e + 2)) : ℝ) : ℂ) *
        (((q ^ 2 * J : ℝ) : ℂ) * (E : ℂ)) := by push_cast; ring
    _ = _ := by rw [hJ]; push_cast; field_simp

include hγ hγ2 hX hM hα₂ hα₃

/-- The pure contribution, its conjugate, and the mixed contribution sum to `-p A`. -/
theorem fusionLocalOneRooted_normalized_tendsto (hlo : γ / 2 < α₁) (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ) (hp : 0 ≤ p) :
    Tendsto (fun z  =>
      (fusionLocalR1 P M γ α₁ α₂ α₃ p z + fusionLocalR2 P M γ α₁ α₂ α₃ p z +
        star (fusionLocalR1 P M γ α₁ α₂ α₃ p z)) / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ))
      (nhdsWithin 0 {0}ᶜ) (nhds (-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ)) := by
  have h1 : Filter.Tendsto (fun z : ℂ => fusionLocalR1 P M γ α₁ α₂ α₃ p z / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds  ((-p / 4 * (γ ^ 2 / 2 - γ * α₁) / (γ ^ 2 / 2 - γ * α₁ + 1) * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ) ) := by
      obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
      have h : Tendsto (fun z : ℂ => fusionLocalR1 P M γ α₁ α₂ α₃ p z / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * ((1 / ((γ ^ 2 / 2 - γ * α₁ + 1) * (γ ^ 2 / 2 - γ * α₁ + 2)) : ℝ) * ((∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y) * ((∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P).toReal : ℂ))))) := by
          obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
          have h := fusionScaledTimeIntegral_tendsto hX hγ hγ2 hM hlo.le hα₁ hα₂ hα₃ (-p - 1) (by linarith) (by
              unfold planarWirtingerKernel
              fun_prop) (planar_wirtinger_integral hk hβ hβ2 1 (by norm_num)).1 (γ ^ 2 / 2 - γ * α₁) (by linarith)
          apply (((tendsto_const_nhds (x := ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ))).mul h).mono_left (show nhdsWithin _ _ ≤ _ from nhdsWithin_le_nhds)).congr' 
          have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
            have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
              (continuous_norm.tendsto _).eventually_lt_const (by simp)
            exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
          filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
          have hz0 : z ≠ 0 := by assumption
          rw [show fusionLocalR1 P M γ α₁ α₂ α₃ p z = ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ) *  ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *  ∫ y : ℂ, planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y * (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ)   by
              let κ := γ * (Q γ - α₁)
              have hκ := fusion_exponent_eq α₁ hγ.ne'
              have hpoint : ∀ᵐ t  ∂volume.restrict (Set.Icc 0 1),
                  z ^ 2 * ((1 - t : ℝ) *
                     ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
                       ∫ x in Metric.ball (0 : ℂ) (1 / 2),
                        (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (x - t * z) ^ 2 ∂M ω  ∂P ) =
                  (‖z‖ ^ κ : ℝ) * (((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
                     ∫ y , planarWirtingerKernel (γ ^ 2 / 2) (γ * α₁) 1 y *
                      (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ) ) := by
                filter_upwards [ae_restrict_mem measurableSet_Icc,
                  ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
                have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                have htz  := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz0
                have htz4 : ‖(t : ℂ) * z‖ ≤ 1 / 4 := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
                  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by linarith)
                rw [fusion_localR1_rooting γ hX α₁ hγ hγ2 α₂ hM α₃ _ htz hβ hα₁ hα₂ hα₃ (by linarith) htz4,
                  fusion_localR1_reference_scaled γ hX α₁ hγ hγ2 α₂ hM α₃ _ htz,
                  ← hκ]
                have hfac : z ^ 2 * (‖(t : ℂ) * z‖ ^ κ : ℝ) / ((t : ℂ) * z) ^ 2 = (‖z‖ ^ κ : ℝ) * (t ^ (κ - 2) : ℝ) := by
                    rw [show ‖t * z‖ = t * ‖z‖ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le], Real.mul_rpow htpos.le (norm_nonneg _), show t ^ κ = t ^ (κ - 2) * t ^ (2 : ℕ) by
                        rw [← Real.rpow_natCast, ← Real.rpow_add htpos]
                        simp]
                    push_cast
                    field_simp [Complex.ofReal_ne_zero.mpr htpos.ne']
                have he : κ - 2 = γ ^ 2 / 2 - γ * α₁ := by grind
                rw [he] at hfac
                push_cast
                grind
              unfold fusionLocalR1
              rw [mul_assoc, ← integral_const_mul, integral_congr_ae hpoint, integral_const_mul, ← mul_assoc]]
          have hcancel (a b c : ℂ) (hb : b ≠ 0) : a * b * c / b = a * c := by
            field_simp
          exact (hcancel _ _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _).ne')).symm
      have hW := (planar_wirtinger_integral hk hβ hβ2 1 (by norm_num)).2
      simp only [norm_one, Real.one_rpow, one_pow, div_one, Complex.ofReal_one, mul_one] at hW
      rw [show γ ^ 2 / 2 / 2 = γ ^ 2 / 4 by ring, show 2 + γ ^ 2 / 2 - γ * α₁ = γ ^ 2 / 2 - γ * α₁ + 2 by ring] at hW
      rw [fusion_pure_coefficient p (by linarith) hW, fusion_planarGauss_real hk hβ hβ2 hβlin,
        fusion_local_inverse_coefficient_eq hγ hγ2 hX α₁ α₂ α₃ hM] at h
      simpa only [gammaHalfRootedCoefficient, ENNReal.rpow_eq_pow, Complex.ofReal_mul] using h
  have h2 : Tendsto (fun z : ℂ => fusionLocalR2 P M γ α₁ α₂ α₃ p z / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds  ((-p / 2 * (γ ^ 2 / 2 - γ * α₁ + 2) / (γ ^ 2 / 2 - γ * α₁ + 1) * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ) ) := by
      obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
      have h : Tendsto (fun z : ℂ => fusionLocalR2 P M γ α₁ α₂ α₃ p z / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds (((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * ((1 / ((γ ^ 2 / 2 - γ * α₁ + 1) * (γ ^ 2 / 2 - γ * α₁ + 2)) : ℝ) * ((∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ)) * ((∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ (-p - 1) ∂P).toReal : ℂ))))) := by
          obtain ⟨hk, hβ, hβ2, hβlin, _, _⟩ := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
          have hK : Integrable (fun y : ℂ => (planarMixedKernel _ _ 1 y : ℂ)) volume :=
            (planar_mixed_integral hk hβ hβ2 1 (by norm_num)).1.ofReal
          have h := fusionScaledTimeIntegral_tendsto hX hγ hγ2 hM hlo.le hα₁ hα₂ hα₃ (-p - 1) (by linarith) (by
              unfold planarMixedKernel
              fun_prop) hK (γ ^ 2 / 2 - γ * α₁) (by linarith)
          simp only [integral_complex_ofReal] at h
          apply (((tendsto_const_nhds (x := ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ))).mul h).mono_left (show nhdsWithin _ _ ≤ _ from nhdsWithin_le_nhds)).congr' 
          have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
            have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
              (continuous_norm.tendsto _).eventually_lt_const (by simp)
            exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
          filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
          have hz0 : z ≠ 0 := by assumption
          rw [show fusionLocalR2 P M γ α₁ α₂ α₃ p z = ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ) *  ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *  ∫ y : ℂ, (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) * (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ)   by
              let κ := γ * (Q γ - α₁)
              have hκ := fusion_exponent_eq α₁ hγ.ne'
              have hpoint : ∀ᵐ t  ∂volume.restrict (Set.Icc 0 1),
                  z * star z * ((1 - t : ℝ) *
                     ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![t * z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
                       ∫ x in Metric.ball (0 : ℂ) (1 / 2),
                        (gammaHalfKernel γ α₁ α₂ α₃ (t * z) x : ℂ) / (‖x - t * z‖ ^ 2 : ℝ) ∂M ω  ∂P ) =
                  (‖z‖ ^ κ : ℝ) * (((1 - t) * t ^ (γ ^ 2 / 2 - γ * α₁) : ℝ) *
                     ∫ y , (planarMixedKernel (γ ^ 2 / 2) (γ * α₁) 1 y : ℝ) *
                      (fusionScaledFactor P M γ α₁ α₂ α₃ (-p - 1) y ((t : ℂ) * z) : ℂ) ) := by
                filter_upwards [ae_restrict_mem measurableSet_Icc,
                  ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
                have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                have htz  := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz0
                have htz4 : ‖(t : ℂ) * z‖ ≤ 1 / 4 := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
                  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by linarith)
                rw [fusion_localR2_rooting hX hγ hγ2 hM hβ hα₁ hα₂ hα₃ htz htz4 (by linarith),
                  fusion_localR2_reference_scaled hX hγ hγ2 hM α₁ α₂ α₃ htz]
                have hfac := fusion_mixed_time_scaling_factor (γ ^ 2 / 2 - γ * α₁) htpos hz0
                have he : γ ^ 2 / 2 - γ * α₁ + 2 = κ := by grind
                rw [he] at hfac
                push_cast
                grind
              unfold fusionLocalR2
              rw [mul_assoc _ z _, mul_assoc, ← integral_const_mul, integral_congr_ae hpoint, integral_const_mul, ← mul_assoc]]
          have hcancel (a b c : ℂ) (hb : b ≠ 0) : a * b * c / b = a * c := by
            field_simp
          exact (hcancel _ _ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _).ne')).symm
      have hJ := (planar_mixed_integral hk hβ hβ2 1 (by norm_num)).2
      simp only [norm_one, Real.one_rpow, mul_one] at hJ
      rw [show γ ^ 2 / 2 / 2 = γ ^ 2 / 4 by ring, show 2 + γ ^ 2 / 2 - γ * α₁ = γ ^ 2 / 2 - γ * α₁ + 2 by ring] at hJ
      rw [fusion_mixed_coefficient p (by linarith) hJ, fusion_planarGauss_real hk hβ hβ2 hβlin,
        fusion_local_inverse_coefficient_eq hγ hγ2 hX α₁ α₂ α₃ hM] at h
      simpa only [gammaHalfRootedCoefficient, ENNReal.rpow_eq_pow, Complex.ofReal_mul] using h
  have h := (h1.add h2).add h1.star
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  simp only [star_div₀, hreal, ← add_div] at h
  have he : -1 < γ ^ 2 / 2 - γ * α₁ := by
    have hd := fusion_taylor_parameters α₁ hγ hα₁ hlo hsq
    linarith only [hd.2.2.2.1]
  have halg (p e A : ℝ) (he : -1 < e) :
       -p / 4 * e / (e + 1) * A  +  -p / 2 * (e + 2) / (e + 1) * A  +
         -p / 4 * e / (e + 1) * A  = -p * A := by
    field_simp [show e + 1 ≠ 0 by linarith]
    ring
  have hc := congrArg Complex.ofReal (halg p (γ ^ 2 / 2 - γ * α₁)
    (gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p) he)
  simp only [Complex.ofReal_add] at hc
  rw [hc] at h
  exact h

omit hγ2

/-- The one-rooted contribution has the exact planar coefficient and an `o(|z|^(γ(Q - α₁)))`
remainder [KRV, Lemma 9.2]. -/
theorem gammaHalf_oneRooted_Taylor_asymptotic (hγ₂ : γ ^ 2 < 4) (hα₁ : γ / 2 < α₁) (hγsq : 2 < γ ^ 2) (hα₁₂ : α₁ < 2 / γ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let κ := γ * (Q γ - α₁)
    ∃ r ,
      (∀ z, gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p z =
         -(p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)  *
          (‖z‖ ^ κ : ℝ) + r z) ∧ IsComplexLittleOAtZero κ r := by
  intro p κ
  have hγ2 : γ < 2 := by nlinarith
  have hp : 0 ≤ p := (div_pos (by linarith) hγ).le
  let F := gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p
  let C : ℂ := -(p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p)
  refine ⟨fun z => F z - C * (‖z‖ ^ κ : ℝ), ?_, ?_⟩
  · grind
  · apply  show ∀ (h : Tendsto (fun z => F z / (‖z‖ ^ κ : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds C)), IsComplexLittleOAtZero κ  fun z => F z - C * (‖z‖ ^ κ : ℝ)  by
        intro h
        have hn := continuous_norm.continuousAt.tendsto.comp (h.sub (tendsto_const_nhds (x := C)))
        simp only [sub_self, norm_zero, Function.comp_def] at hn
        unfold IsComplexLittleOAtZero
        rw [show  {z : ℂ | z ≠ 0}  = {0}ᶜ by rfl]
        exact hn.congr' (by
            filter_upwards [self_mem_nhdsWithin] with z hz
            have hr : 0 < ‖z‖ ^ κ := Real.rpow_pos_of_pos (norm_pos_iff.mpr (by assumption)) κ
            have halg (a b c : ℂ) (hb : b ≠ 0) : a / b - c = (a - c * b) / b := by
              field_simp
            simp [halg _ _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), Real.norm_of_nonneg hr.le]) 
    simpa only [F, C, κ, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul] using
       show Tendsto (fun z : ℂ => gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p z / (‖z‖ ^ (γ * (Q γ - α₁)) : ℝ)) (nhdsWithin 0 {0}ᶜ) (nhds ((-p * gammaHalfRootedCoefficient P M γ α₁ α₂ α₃ p : ℝ) : ℂ)) by
        let κ := γ * (Q γ - α₁)
        let E1 := fusionPureSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ
        let E2 := fusionMixedSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ
        let R1 := fun z : ℂ => ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *
           ∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * E1 ((t : ℂ) * z) 
        have hκ : κ < 2 := (fusion_taylor_parameters (γ := γ) α₁ hγ hα₁₂ hα₁ hγsq).2.2.2.2.2
        obtain ⟨C1, hC1, hb1⟩ := fusion_exteriorR1_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁₂ hα₂ hα₃ hp
        obtain ⟨C2, hC2, hb2⟩ := fusion_exteriorR2_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁₂ hα₂ hα₃ hp
        have h1 := fusion_normalized_tendsto_of_littleO (κ := κ) (F := R1) (fusion_quadratic_time_error (κ := κ) (C := C1) E1 hC1.le hκ fun z hz hz4 => (hb1 z hz hz4).2)
        have h := (((fusionLocalOneRooted_normalized_tendsto (P := P) (X := X) (γ := γ) (M := M) p hγ hγ2 hX α₁ α₂ α₃ hM hα₂ hα₃ hα₁ hγsq hα₁₂ hp).add h1).add (fusion_normalized_tendsto_of_littleO (κ := κ) (F :=  fun z : ℂ => ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *
                                                                                             ∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * E2 ((t : ℂ) * z)  ) (fusion_mixed_quadratic_time_error (κ := κ) (C := C2) E2 hC2.le hκ fun z hz hz4 => (hb2 z hz hz4).2))).add h1.star
        simp only [add_zero, star_zero] at h
        apply h.congr'
        have hz4 : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, ‖z‖ ≤ 1 / 4 := by
          have h : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < 1 / 4 :=
            (continuous_norm.tendsto _).eventually_lt_const (by simp)
          exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
        filter_upwards [hz4, self_mem_nhdsWithin] with z hz4 hz
        have hz0 : z ≠ 0 := by assumption
        have hs1 : gammaHalfRootedR1 P M γ α₁ α₂ α₃ p z = fusionLocalR1 P M γ α₁ α₂ α₃ p z + ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) * z ^ 2 *  ∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * fusionPureSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ ((t : ℂ) * z)  := by
            let B := Metric.ball (0 : ℂ) (1 / 2)
            let F := fusionPureSpatial P M γ α₁ α₂ α₃ p univ
            let L := fusionPureSpatial P M γ α₁ α₂ α₃ p B
            let E := fusionPureSpatial P M γ α₁ α₂ α₃ p Bᶜ
            obtain ⟨CL, _, hbL⟩ := fusion_localR1_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (p := p) hX hγ hγ2 hM α₁ α₂ α₃ hα₁ hα₁₂ hα₂ hα₃ hp
            obtain ⟨CE, _, hbE⟩ := fusion_exteriorR1_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁₂ hα₂ hα₃ hp
            have hc := congrArg (fun q  =>  (-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) * z ^ 2  * q) (fusion_time_split (F := F) (L := L) (E := E) (z := z) (fusion_time_integrable_of_power_bound (F := L) (z := z) (fusionPureSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := B) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet α₁ α₂ α₃ p) CL _ (by
                                                                                                                        have hd := fusion_taylor_parameters (γ := γ) α₁ hγ hα₁₂ hα₁ hγsq
                                                                                                                        linarith) hbL hz0 hz4) (fusion_time_integrable_of_power_bound (F := E) (z := z) (fusionPureSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := Bᶜ) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet.compl α₁ α₂ α₃ p) CE 0 (by norm_num) (fun w hw hw4 => by simpa only [E, fusionPureSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2) hz0 hz4) (by
                                                                                              filter_upwards [ae_restrict_mem measurableSet_Icc,
                                                                                                ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
                                                                                              simpa only [F, L, E, fusionPureSpatial, Measure.restrict_univ] using
                                                                                                fusion_pureSpatial_expectation_split (P := P) (X := X) (M := M) (p := p) γ α₁ α₂ α₃ (t * z) hX hγ hγ2 hM (by nlinarith) hα₁₂ hα₂ hα₃ hp (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz0) (by
                                                                                                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
                                                                                                  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4)))
            simpa only [gammaHalfRootedR1, fusionLocalR1, F, L, E, fusionPureSpatial, Measure.restrict_univ, ENNReal.rpow_eq_pow, mul_add] using hc
        change _ = _ + R1 z at hs1
        have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
        dsimp only [κ]
        simp only [gammaHalfOneRootedTerm, gammaHalfRootedR3, hs1, show gammaHalfRootedR2 P M γ α₁ α₂ α₃ p z = fusionLocalR2 P M γ α₁ α₂ α₃ p z + ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) * z * star z *  ∫ t in Icc (0 : ℝ) 1, (1 - t : ℝ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p (Metric.ball (0 : ℂ) (1 / 2))ᶜ ((t : ℂ) * z)  by
            let B := Metric.ball (0 : ℂ) (1 / 2)
            let F := fusionMixedSpatial P M γ α₁ α₂ α₃ p univ
            let L := fusionMixedSpatial P M γ α₁ α₂ α₃ p B
            let E := fusionMixedSpatial P M γ α₁ α₂ α₃ p Bᶜ
            obtain ⟨CL, _, hbL⟩ := fusion_localR2_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (p := p) hX hγ hγ2 hM α₁ α₂ α₃ hα₁ hα₁₂ hα₂ hα₃ hp
            obtain ⟨CE, _, hbE⟩ := fusion_exteriorR2_expectation_bound (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) hX hγ hγ2 hM hα₁₂ hα₂ hα₃ hp
            simpa only [gammaHalfRootedR2, fusionLocalR2, F, L, E, B, fusionMixedSpatial,
              Measure.restrict_univ, ENNReal.rpow_eq_pow, Complex.ofReal_pow, mul_add] using  congrArg (fun q  =>  (-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) * z * star z  * q) (fusion_time_split (F := F) (L := L) (E := E) (z := z) (fusion_time_integrable_of_power_bound (F := L) (z := z) (fusionMixedSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := B) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet α₁ α₂ α₃ p) CL _ (by
                                                                                                                                                                                          have hd := fusion_taylor_parameters (γ := γ) α₁ hγ hα₁₂ hα₁ hγsq
                                                                                                                                                                                          linarith) hbL hz0 hz4) (fusion_time_integrable_of_power_bound (F := E) (z := z) (fusionMixedSpatial_measurable (P := P) (X := X) (γ := γ) (M := M) (B := Bᶜ) hX hγ hγ2 hM Metric.isOpen_ball.measurableSet.compl α₁ α₂ α₃ p) CE 0 (by norm_num) (fun w hw hw4 => by simpa only [E, fusionMixedSpatial, Real.rpow_zero, mul_one] using (hbE w hw hw4).2) hz0 hz4) (by
                                                                                                                                                                filter_upwards [ae_restrict_mem measurableSet_Icc,
                                                                                                                                                                  ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
                                                                                                                                                                simpa only [F, L, E, fusionMixedSpatial, Measure.restrict_univ] using
                                                                                                                                                                  fusion_mixedSpatial_expectation_split (P := P) (X := X) (γ := γ) (M := M) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (p := p) (z := t * z) hX hγ hγ2 hM (by nlinarith) hα₁₂ hα₂ hα₃ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz0) (by
                                                                                                                                                                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
                                                                                                                                                                    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz4) hp)), star_add,
          star_div₀, hreal]
        ring 

end DOZZ.Proofs
