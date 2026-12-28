module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.BPZ.FourPointWard
import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.BPZ.FourPointWardExt
public import DOZZ.FourPoint.BPZ.GCutoff
public import DOZZ.FourPoint.BPZ.SoftLimitB
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.BPZ.WardG
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.WeakConv
public import DOZZ.FourPoint.BPZ.BPZAssemblyA
public import DOZZ.FourPoint.BPZ.WirtingerMoment
public import DOZZ.Statements.FourPoint.FourPointT
import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.FourPoint.BPZ.MomentLimitB
import DOZZ.FourPoint.BPZ.MomentReg
import DOZZ.FourPoint.Fusion.OneRootedTaylor
import DOZZ.GMC.Construction.GMCMeasurableVersion
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DOZZ.FourPoint.BPZ.SoftUniform

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Clearing the common denominator in a three-term combination. -/
theorem bpz_gauss_div_combo {d W2 X W1 Y T : ℂ} (hd : d ≠ 0)
    (h : d * W2 + X * W1 - Y * T = 0) : W2 + X / d * W1 - Y / d * T = 0 := by
  grind

variable {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hχ : χ = γ / 2 ∨ χ = 2 / γ)

include hγ hχ

/-- The Gauss hypergeometric relation from the Ward identity. Multiplying the target by
`z (1 - z)`, the defect equals `-s K χ²` times the Ward relation, plus multiples of the scalar
identities `bpz_gauss_factor`, `bpz_gauss_C_eq`, `bpz_gauss_sum_eq` and `bpz_gauss_J_coeff`. -/
theorem bpz_gauss_of_ward {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {K J T : ℝ} {E₁ D₁ D₂ W1 W2 : ℂ} (hT : T = K * J) (hW1 : W1 = -(fourPointSExp γ (-χ) α₁ α₂ α₃ * K * (γ * χ / 2) : ℝ) * E₁) (hW2 : W2 = (fourPointSExp γ (-χ) α₁ α₂ α₃ * (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) * K *
        (γ * χ / 2) ^ 2 : ℝ) * D₂ -
      (fourPointSExp γ (-χ) α₁ α₂ α₃ * K * (γ * χ / 2) * (γ * χ / 2 - 1) : ℝ) * D₁) (hward : (-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) * J +
        ((γ * χ / 2 : ℝ) * (2 * z - 1) - (γ * α₁ / 2 : ℝ) * (z - 1) -
          (γ * α₂ / 2 : ℝ) * z) * E₁ +
        (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) * D₁ =
      (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1 : ℝ) * (γ ^ 2 / 4 : ℝ) *
        (J - z * (z - 1) * D₂)) :
    W2 + ( gaussParameterC γ χ α₁  - z * ( gaussParameterA γ χ α₁ α₂ α₃  +
         gaussParameterB γ χ α₁ α₂ α₃  + 1)) / (z * (1 - z)) * W1 -
       gaussParameterA γ χ α₁ α₂ α₃  *  gaussParameterB γ χ α₁ α₂ α₃  /
        (z * (1 - z)) * T = 0 := by
  have hγ0  := hγ.ne'
  have hQ : χ * Q γ = χ ^ 2 + 1 := by
      rcases hχ with rfl | rfl
      · unfold Q
        grind
      · unfold Q
        field_simp
  have hC := congrArg (fun x : ℝ => (x : ℂ)) (show gaussParameterC γ χ α₁ = χ * (α₁ - χ) by
      unfold gaussParameterC
      grind)
  have hAB := congrArg (fun x : ℝ => (x : ℂ)) (show gaussParameterA γ χ α₁ α₂ α₃ + gaussParameterB γ χ α₁ α₂ α₃ + 1 = χ * (α₁ + α₂ - 2 * χ) by
      unfold gaussParameterA gaussParameterB
      grind)
  have hF := congrArg (fun x : ℝ => (x : ℂ)) (show (χ ^ 2 - γ * χ / 2) * (1 - γ * χ / 2) = 0 by grind)
  have hJ := congrArg (fun x : ℝ => (x : ℂ)) (show -(fourPointSExp γ (-χ) α₁ α₂ α₃ * χ ^ 2) * ((fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) * (γ ^ 2 / 4) - (-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2)) - gaussParameterA γ χ α₁ α₂ α₃ * gaussParameterB γ χ α₁ α₂ α₃ = 0 by
      rcases hχ with rfl | rfl <;>
      · unfold fourPointSExp gaussParameterA gaussParameterB Q
        grind)
  push_cast at hC hAB hF hJ
  refine bpz_gauss_div_combo (mul_ne_zero hz0 (sub_ne_zero.mpr (Ne.symm hz1))) ?_
  subst hT hW1 hW2
  push_cast at hward ⊢
  linear_combination  -(↑(fourPointSExp ..) * (K : ℂ) * (χ : ℂ) ^ 2)  * hward +
     ↑(fourPointSExp ..) * (K : ℂ) * (z * (z - 1)) * D₁  * hF +
     ↑(fourPointSExp ..) * (K : ℂ) * E₁ *  -((γ : ℂ) * χ / 2)   * hC +
     ↑(fourPointSExp ..) * (K : ℂ) * E₁ * ((γ : ℂ) * χ / 2) * z  * hAB +
     (K : ℂ) * J  * hJ

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The complex combination `(a + i b - i c + d) / 2` of four real numbers. -/
def bpzWCL_comb (a b c d : ℝ) : ℂ :=
  ((a : ℂ) + Complex.I * (b : ℂ) - Complex.I * (c : ℂ) + (d : ℂ)) / 2

/-- The `x`-integrand of the real Ward identity for `ℓ ∘ g` in the direction `v`. -/
def bpzWCL_F (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v x : ℂ) : ℝ :=
  fderiv ℝ (fun x => ℓ (bpzG z x) * bpzTildeWeight γ χ α₁ α₂ z x) x v *
    normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ))

/-- The dominating weight `(1 + |x - z|^{-2}) k(x)`. -/
def bpzWCL_g (γ χ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x

/-- The combination commutes with integration. -/
theorem bpzWCL_integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    bpzWCL_comb (∫ t, a t ∂μ) (∫ t, b t ∂μ) (∫ t, c t ∂μ) (∫ t, d t ∂μ) =
      ∫ t, bpzWCL_comb (a t) (b t) (c t) (d t) ∂μ := by
  unfold bpzWCL_comb
  have h1 : Integrable (fun t => (a t : ℂ)) μ := ha.ofReal
  have h2 : Integrable (fun t => Complex.I * (b t : ℂ)) μ := hb.ofReal.const_mul _
  have h3 : Integrable (fun t => Complex.I * (c t : ℂ)) μ := hc.ofReal.const_mul _
  have h4 : Integrable (fun t => (d t : ℂ)) μ := hd.ofReal
  have h12 : Integrable (fun t => _ + Complex.I * _) μ := h1.add h2
  have h123 : Integrable (fun t => _ - Complex.I * _) μ :=
    h12.sub h3
  simp [integral_div, integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_complex_ofReal]

/-- The combination is homogeneous. -/
theorem bpzWCL_comb_mul (r a b c d : ℝ) :
    bpzWCL_comb (r * a) (r * b) (r * c) (r * d) = r * bpzWCL_comb a b c d := by
  unfold bpzWCL_comb
  push_cast
  ring

/-- The weight `k` is dominated by the dominating weight. -/
theorem bpzWCL_le_g (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ≤ bpzWCL_g γ χ α₁ α₂ α₃ z x := by
  have h := bpz_rpow_neg_two_nonneg (norm_nonneg (x - z))
  exact le_mul_of_one_le_left (bpzSoftWeight_nonneg ..) (by linarith)

/-- `|k / (z - x)| ≤ (1 + |x - z|^{-2}) k`. -/
theorem bpzWCL_norm_div_le {k : ℝ} (hk : 0 ≤ k) (x z : ℂ) :
    ‖k / (z - x)‖ ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k := by
  rcases eq_or_ne x z with rfl | hxz
  · simp_all
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk, norm_sub_rev ..,
      bpz_rpow_neg_two (by positivity)]
    have h1 : ‖x - z‖⁻¹ ≤ 1 + (‖x - z‖ ^ 2)⁻¹ := by
      rw [← inv_pow]
      nlinarith
    exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right h1 hk)

/-- `|k / (z - x)²| ≤ (1 + |x - z|^{-2}) k`. -/
theorem bpzWCL_norm_div_sq_le {k : ℝ} (hk : 0 ≤ k) (x z : ℂ) :
    ‖k / (z - x) ^ 2‖ ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k := by
  rcases eq_or_ne x z with rfl | hxz
  · simp_all
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk, norm_sub_rev ..,
      bpz_rpow_neg_two (by positivity)]
    grind

/-- On the regular region the integrand is dominated by a multiple of the weight `g`. -/
theorem bpzWCL_F_bound {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ∃ A , 0 ≤ A ∧ ∀ x ∈ bpzRegular z,
      |bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x| ≤ A * bpzWCL_g γ χ α₁ α₂ α₃ z x := by
  obtain ⟨A, hA0, hA⟩ := bpz_g_fderiv_bound     hz0 hz1 ℓ v
  refine ⟨A, hA0, fun x hx => ?_⟩
  have hn : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) :=
    Real.rpow_nonneg (bpz_normPlus_pos x).le _
  unfold bpzWCL_F bpzWCL_g
  rw [abs_mul, abs_of_nonneg hn, bpzSoftWeight_zero_eq]
  refine (mul_le_mul_of_nonneg_right (hA x hx) hn).trans (le_of_eq ?_)
  ring

/-- The integrand is measurable. -/
theorem bpzWCL_F_measurable (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    Measurable (bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v) :=
  (measurable_fderiv_apply_const ℝ _ v).mul (bpz_measurable_normPlus.pow_const _)

/-- Integrability of `k` from integrability of `g`. -/
theorem bpzWCL_integrable_k {z : ℂ} {m : Measure ℂ}
    (hg : Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m) :
    Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) m :=
  hg.mono' (measurable_bpzSoftWeight 0 z).aestronglyMeasurable (Eventually.of_forall fun x => by
    grind [Real.norm_of_nonneg, bpzSoftWeight_nonneg, bpzWCL_le_g])

/-- Integration of a combination `c₀ f + c₁ g + c₂ h` of integrable complex functions. -/
theorem bpzWCL_integral_three {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℂ}
    (c₀ c₁ c₂ : ℂ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ t,  c₀ * f t + c₁ * g t + c₂ * h t  ∂μ =
      c₀ * ∫ t, f t ∂μ + c₁ * ∫ t, g t ∂μ + c₂ * ∫ t, h t ∂μ := by
  have h0  := hf.const_mul c₀
  have h1  := hg.const_mul c₁
  have h2 : Integrable (fun t => c₂ * _) μ := hh.const_mul c₂
  have h01 : Integrable (fun t => c₀ * _ + c₁ * _) μ := h0.add h1
  simp [integral_add h01 h2, integral_add h0 h1, integral_const_mul]

/-- The properties of a sample `m` of the chaos used in the pathwise computation: the weight `g`
is integrable, the four-point mass is positive, and `m` charges only the regular region. -/
def bpzWCL_Good (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (m : Measure ℂ) : Prop :=
  Integrable (bpzWCL_g γ χ α₁ α₂ α₃ z) m ∧
    0 < ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m ∧ ∀ᵐ x ∂m, x ∈ bpzRegular z

/-- The dominating function `I^e ∫ g dm` of the outer integrands. -/
def bpzWCL_dom (γ χ α₁ α₂ α₃ : ℝ) (z : ℂ) (e : ℝ) (m : Measure ℂ) : ℝ :=
  (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ e * ∫ x, bpzWCL_g γ χ α₁ α₂ α₃ z x ∂m

/-- The four-point mass is a measurable function of the sample. -/
theorem bpzWCL_measurable_I {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (z : ℂ) :
    Measurable fun ω => ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω :=
  (measurable_integral_measure (measurable_bpzSoftWeight 0 z)).comp hMm

/-- The outer integrands built from a complex `x`-integral dominated by `g` are integrable. -/
theorem bpzWCL_outer_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {z : ℂ} {e : ℝ} {f : ℂ → ℂ} (hf : Measurable f)
    (hfg : ∀ x, ‖f x‖ ≤ bpzWCL_g γ χ α₁ α₂ α₃ z x)
    (hgood : ∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω))
    (hdom : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z e (M ω)) P) :
    Integrable (fun ω => ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ e : ℝ) *
      ∫ x, f x ∂M ω) P := by
  refine hdom.mono' ((Complex.measurable_ofReal.comp
    ((bpzWCL_measurable_I hMm z).pow_const e)).aestronglyMeasurable.mul ((bpz_stronglyMeasurable_integral_measure hf.stronglyMeasurable).comp_measurable hMm).aestronglyMeasurable) ?_
  filter_upwards [hgood] with ω hω
  obtain ⟨hg, hpos, -⟩ := hω
  have h0  := Real.rpow_nonneg hpos.le e
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hg (Eventually.of_forall hfg)) h0

/-- The power `I^r` of the four-point mass is integrable if `I^{r-1} ∫ g` is. -/
theorem bpzWCL_outer_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    (hMm : Measurable M) {z : ℂ} {r : ℝ}
    (hgood : ∀ᵐ ω ∂P, bpzWCL_Good γ χ α₁ α₂ α₃ z (M ω))
    (hdom : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z (r - 1) (M ω)) P) :
    Integrable (fun ω => (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ r) P := by
  refine hdom.mono' ((bpzWCL_measurable_I hMm z).pow_const r).aestronglyMeasurable ?_
  filter_upwards [hgood] with ω hω
  obtain ⟨hg, hpos, -⟩ := hω
  rw [Real.norm_of_nonneg (by positivity)]
  exact (bpzRpow_pred_mul hpos r).symm.trans_le (mul_le_mul_of_nonneg_left (integral_mono (bpzWCL_integrable_k hg) hg (bpzWCL_le_g z))
          (by positivity))

/-- The pathwise identity: for a good sample, the combination of the four `ω`-integrands is
`c₀ I^{-s} + c₁ I^{-s-1} ∫ k/(z - x) + c₂ I^{-s-1} ∫ k/(z - x)²`. -/
theorem bpzWCL_pathwise {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (s : ℝ) {m : Measure ℂ}
    (hm : bpzWCL_Good γ χ α₁ α₂ α₃ z m) :
    bpzWCL_comb ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM 1 x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM 1 x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.reCLM Complex.I x ∂m)
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-(s + 1)) *
          ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z Complex.imCLM Complex.I x ∂m) =
      (-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) *
          ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s) : ℝ) +
        ((γ * χ / 2 : ℝ) * (2 * z - 1) - (γ * α₁ / 2 : ℝ) * (z - 1) -
          (γ * α₂ / 2 : ℝ) * z) *
          (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) *
            ∫ x,  bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x  / (z - x) ∂m) +
        (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) *
          (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) *
            ∫ x,  bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x  / (z - x) ^ 2 ∂m) := by
  obtain ⟨hg, hpos, hreg⟩ := hm
  rw [bpzWCL_comb_mul, show bpzWCL_comb _ _ _ _ = ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) * ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m : ℝ) : ℂ) + (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) - ((γ * α₂ / 2 : ℝ) : ℂ) * z) * ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ∂m + ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) * ∫ x, ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2 ∂m by
      have hF (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) : Integrable (bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v) m := by
          obtain ⟨A, -, hA⟩ := bpzWCL_F_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
            hz0 hz1 ℓ v
          refine (hg.const_mul A).mono' (bpzWCL_F_measurable z ℓ v).aestronglyMeasurable ?_
          filter_upwards [hreg] with x hx
          simp_all
      rw [bpzWCL_integral_comb (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop)]
      have hk : Integrable (fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ)) m :=
        (bpzWCL_integrable_k hg).ofReal
      rw [← integral_complex_ofReal, ← bpzWCL_integral_three _ _ _ hk (show Integrable (fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x)) m from hg.mono'  ((Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)).div
                                                                         (measurable_const.sub measurable_id)).aestronglyMeasurable 
                                                                         (Eventually.of_forall fun x => bpzWCL_norm_div_le (bpzSoftWeight_nonneg 0 z x) x z))
        (show Integrable (fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) / (z - x) ^ 2) m from hg.mono'  ((Complex.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)).div
           (by fun_prop)).aestronglyMeasurable 
           (Eventually.of_forall fun x => bpzWCL_norm_div_sq_le (bpzSoftWeight_nonneg 0 z x) x z))]
      refine integral_congr_ae ?_
      filter_upwards [hreg] with x hx
      rw [show bpzWCL_comb _ _ _ _ = (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℂ) * (((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) + (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) - ((γ * α₂ / 2 : ℝ) : ℂ) * z) / (z - x) + ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) / (z - x) ^ 2) by
          have hW : (((fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x 1 : ℝ) : ℂ) + Complex.I * (fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x 1 : ℝ) - Complex.I * (fderiv ℝ (fun y => (bpzGfun z y).re * bpzTildeWeight γ χ α₁ α₂ z y) x Complex.I : ℝ) + (fderiv ℝ (fun y => (bpzGfun z y).im * bpzTildeWeight γ χ α₁ α₂ z y) x Complex.I : ℝ)) / 2 = (bpzTildeWeight γ χ α₁ α₂ z x : ℂ) * ((-1 + z * (z - 1) / (z - x) ^ 2) + bpzGfun z x * ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1))) := by
              obtain ⟨L, hL, hW, -⟩ := bpz_tildeWeight_hasFDerivAt     hx
              have hg' := (show HasDerivAt (bpzGfun z) (-1 + z * (z - 1) / (z - x) ^ 2) x by
                  have hzx  := sub_ne_zero.mpr hx.2.2.symm
                  have hN : HasDerivAt (fun y : ℂ => y * (y - 1)) (1 * _ + x * 1) x :=
                    (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)
                  have hD : HasDerivAt (fun y : ℂ => z - y) (-1) x := (hasDerivAt_id x).const_sub z
                  have h := hN.div hD hzx
                  unfold bpzGfun
                  convert h using 1
                  grind).hasFDerivAt.restrictScalars ℝ
              have hF : HasFDerivAt (fun y => (bpzGfun z y).re * _)
                  ((bpzGfun z x).re • L + bpzTildeWeight γ χ α₁ α₂ z x •
                    Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
                      (ContinuousLinearMap.toSpanSingleton ℂ _))) x :=
                (Complex.reCLM.hasFDerivAt.comp x hg').mul hL
              have hG : HasFDerivAt (fun y => (bpzGfun z y).im * _)
                  ((bpzGfun z x).im • L + bpzTildeWeight γ χ α₁ α₂ z x •
                    Complex.imCLM.comp (ContinuousLinearMap.restrictScalars ℝ
                      (ContinuousLinearMap.toSpanSingleton ℂ _))) x :=
                (Complex.imCLM.hasFDerivAt.comp x hg').mul hL
              rw [hF.fderiv, hG.fderiv]
              simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
                Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
              grind [bpz_wirt_product_alg]
          rw [show (-1 + z * (z - 1) / (z - x) ^ 2) + bpzGfun z x * ((γ * χ / 2 : ℝ) / (x - z) - (γ * α₁ / 2 : ℝ) / x - (γ * α₂ / 2 : ℝ) / (x - 1)) = ((-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) : ℂ) + (((γ * χ / 2 : ℝ) : ℂ) * (2 * z - 1) - ((γ * α₁ / 2 : ℝ) : ℂ) * (z - 1) - ((γ * α₂ / 2 : ℝ) : ℂ) * z) / (z - x) + ((1 - γ * χ / 2 : ℝ) : ℂ) * (z * (z - 1)) / (z - x) ^ 2 by
              obtain ⟨h0, h1, hz⟩ := hx
              unfold bpzGfun
              rw [bpz_g_coefficients_alg h0 (sub_ne_zero.mpr h1) (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hz.symm)]
              push_cast
              ring] at hW
          unfold bpzWCL_comb bpzWCL_F
          simp only [Complex.reCLM_apply, Complex.imCLM_apply, show bpzG = bpzGfun from rfl]
          rw [bpzSoftWeight_zero_eq]
          generalize normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) = r
          push_cast at hW ⊢
          grind]
      ring, show -(s + 1) = -s - 1 by ring]
  have hIc : ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s - 1) : ℝ) *
      (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m : ℝ) =
        (((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂m) ^ (-s) : ℝ) : ℂ) := by
    exact_mod_cast  bpzRpow_pred_mul hpos _ 
  grind

/-- **The combination of the four real Ward left sides.** For the test functions `Re g`, `Im g`
in the directions `1`, `i`, the combination `(L_{Re,1} + i L_{Im,1} - i L_{Re,i} + L_{Im,i}) / 2`
of the left sides `bpzWardLHS` is the explicit combination of the moments `J`, `E₁`, `D₁`. -/
theorem bpz_wardLHS_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ( bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM 1  +
        Complex.I *  bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM 1  -
        Complex.I *  bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.reCLM Complex.I  +
         bpzWardLHS P M γ χ α₁ α₂ α₃ s z Complex.imCLM Complex.I ) / 2 =
      (-1 - γ * χ / 2 + γ * (α₁ + α₂) / 2 : ℝ) *  bpzMomJ P M γ χ α₁ α₂ α₃ s z  +
        ((γ * χ / 2 : ℝ) * (2 * z - 1) - (γ * α₁ / 2 : ℝ) * (z - 1) -
          (γ * α₂ / 2 : ℝ) * z) * bpzMomE1 P M γ χ α₁ α₂ α₃ s z +
        (1 - γ * χ / 2 : ℝ) * (z * (z - 1)) * bpzMomD1 P M γ χ α₁ α₂ α₃ s z := by
  have hq1 : 1 ≤ s + 1 := by linarith
  obtain ⟨hgood, hdom⟩ := (show (∀ᵐ ω ∂P, bpzWCL_Good ..) ∧ Integrable (fun ω => bpzWCL_dom ..) P by
      refine ⟨?_, bpz_singular_dom_integrable P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1⟩
      filter_upwards [bpz_singular_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hq1 hz0 hz1,
        bpz_ae_regular P X hX hγ hγ2 M hM z] with ω hω hreg
      obtain ⟨hg, hpos, hfin⟩ := hω
      refine ⟨hg, ?_, hreg⟩
      have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
      grind [bpzSoftI_eq_integral, ENNReal.toReal_pos, hfin.ne])
  have hdom' : Integrable (fun ω => bpzWCL_dom γ χ α₁ α₂ α₃ z (-s - 1) (M ω)) P := by
    rwa [show -s - 1 = -(s + 1) by ring]
  have hF := fun (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) => (show Integrable (fun ω => (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(s + 1)) * ∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x ∂M ω) P by
      obtain ⟨A, -, hA⟩ := (show ∃ A , 0 ≤ A ∧ ∀ m : Measure ℂ, Integrable _ m → (∀ᵐ x ∂m, x ∈ bpzRegular z) → ‖∫ x, bpzWCL_F γ χ α₁ α₂ α₃ z ℓ v x ∂m‖ ≤ A * ∫ x, bpzWCL_g γ χ α₁ α₂ α₃ z x ∂m by
          obtain ⟨A, hA0, hA⟩ := bpzWCL_F_bound (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
            hz0 hz1 ℓ v
          refine ⟨A, hA0, fun m hg hreg => ?_⟩
          rw [← integral_const_mul]
          refine norm_integral_le_of_norm_le (hg.const_mul A) ?_
          filter_upwards [hreg] with x hx
          simp_all)
      refine (hdom.const_mul A).mono'
        (((bpzWCL_measurable_I hMm z).pow_const _).mul ((measurable_integral_measure (bpzWCL_F_measurable ..)).comp hMm)).aestronglyMeasurable ?_
      filter_upwards [hgood] with ω hω
      obtain ⟨hg, hpos, hreg⟩ := hω
      have h0  := Real.rpow_nonneg hpos.le (-(s + 1))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, ← Real.norm_eq_abs]
      unfold bpzWCL_dom
      exact (mul_le_mul_of_nonneg_left (hA _ hg hreg) h0).trans_eq (by ring))
  have hJ : Integrable (fun ω => ((_ ^ (-s) : ℝ) : ℂ))
      P := (bpzWCL_outer_pow hMm hgood (r := -s) hdom').ofReal
  have hkm : Measurable fun x => ((bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_bpzSoftWeight ..)
  have hE := bpzWCL_outer_complex hMm  (by fun_prop)
    (fun x => bpzWCL_norm_div_le (bpzSoftWeight_nonneg ..) x z) hgood hdom'
  have hD := bpzWCL_outer_complex hMm  (by fun_prop)
    (fun x => bpzWCL_norm_div_sq_le (bpzSoftWeight_nonneg ..) x z) hgood hdom'
  have hLHS : ∀ (ℓ : _) (v : ℂ), bpzWardLHS P M γ χ α₁ α₂ α₃ s z ℓ v =
      ∫ ω, _ *
        ∫ x, bpzWCL_F .. ∂_ ∂P := fun _ _ => rfl
  show bpzWCL_comb .. = _
  rw [hLHS, hLHS, hLHS, hLHS, bpzWCL_integral_comb (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop), integral_congr_ae (hgood.mono fun ω => bpzWCL_pathwise hz0 hz1 s), bpzWCL_integral_three _ _ _ hJ hE hD, integral_complex_ofReal]
  rfl

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The real Ward integrand `(ℓ g(x) - ℓ g(y)) k(x) k(y) K_v(x - y) / 2`. -/
def bpzWCR_H (z : ℂ) (k : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v x y : ℂ) : ℝ :=
  (ℓ (bpzG z x) - ℓ (bpzG z y)) * (k x * k y) * bpzKern v (x - y) / 2

/-- The four real products `a_j w / 2` combine through the four real coefficients `a_j`. -/
theorem bpzWCR_alg (a₁ a₂ a₃ a₄ w : ℝ) :
    ((a₁ * w / 2 : ℝ) + Complex.I * (a₂ * w / 2 : ℝ) -
        Complex.I * (a₃ * w / 2 : ℝ) + (a₄ * w / 2 : ℝ)) / 2 =
       w / 2  *
        ((a₁ + Complex.I * a₂ - Complex.I * a₃ + a₄) / 2) := by
  push_cast
  ring

/-- The Ward integrand with the kernel pairing factored out. -/
theorem bpzWCR_H_eq (z : ℂ) (k : ℂ → ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v x y : ℂ) :
    bpzWCR_H z k ℓ v x y =
      (ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y) * (k x * k y) / 2 := by
  unfold bpzWCR_H
  ring

/-- Off the diagonal, the four real Ward integrands combine into
`(k(x) k(y) - z (z - 1) (k(x)/(z - x)) (k(y)/(z - y))) / 4`. -/
theorem bpzWCR_pointwise {z x y : ℂ} (k : ℂ → ℝ) (hxy : x ≠ y) (hx : x ≠ z) (hy : y ≠ z) :
    ( bpzWCR_H z k Complex.reCLM 1 x y  +
        Complex.I *  bpzWCR_H z k Complex.imCLM 1 x y  -
        Complex.I *  bpzWCR_H z k Complex.reCLM Complex.I x y  +
         bpzWCR_H z k Complex.imCLM Complex.I x y ) / 2 =
      ( k x  *  k y  - z * (z - 1) * (  k x  / (z - x)  * ( k y  / (z - y)))) /
        4 := by
  have h2 : (bpzG z x - bpzG z y) / _ =
      _ := bpz_g_diff_quot hxy hx hy
  have hxy'  := sub_ne_zero.mpr hxy
  have hzx  := sub_ne_zero.mpr hx.symm
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [bpzWCR_H_eq, bpzWCR_H_eq, bpzWCR_H_eq, bpzWCR_H_eq, bpzWCR_alg]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  rw [show ((((bpzG ..).re - (bpzG ..).re) * bpzKern .. : ℝ) +
        Complex.I * ((((bpzG ..).im - (bpzG ..).im) * bpzKern .. : ℝ) : ℂ) -
        Complex.I * ((((bpzG ..).re - (bpzG ..).re) * bpzKern .. : ℝ) : ℂ) +
        ((((bpzG ..).im - (bpzG ..).im) * bpzKern .. : ℝ) : ℂ)) / 2 =
      -(bpzG .. - bpzG z y) / (2 * (x - y)) by
      rw [← Complex.sub_re, ← Complex.sub_im, bpz_wirt_kern_alg,
        bpz_kern_wirtinger (sub_ne_zero.mpr hxy)]
      ring, show -(bpzG .. - bpzG ..) / (2 * (x - y)) =
    -((bpzG .. - bpzG z y) / (x - y)) / 2 by field_simp, h2]
  push_cast
  field_simp
  ring

/-- The Ward integrand is jointly measurable. -/
theorem bpzWCR_H_measurable (z : ℂ) {k : ℂ → ℝ} (hk : Measurable k) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    Measurable (Function.uncurry (bpzWCR_H z k ℓ v)) := by
  have hg  := bpzWardG_measurable z ℓ
  exact ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).mul
    (by fun_prop)).mul
      ((measurable_bpzKern v).comp (measurable_fst.sub measurable_snd))).div_const _

/-- The weight `k` is integrable once the singular weight `(1 + ‖x - z‖^{-2}) k` is. -/
theorem bpzWCR_integrable_k {z : ℂ} {m : Measure ℂ} {k : ℂ → ℝ} (hkm : Measurable k)
    (hk0 : ∀ x, 0 ≤ k x) (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m) :
    Integrable k m := by
  refine hgi.mono' hkm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  grind [Real.norm_eq_abs, abs_of_nonneg, bpz_rpow_neg_two_nonneg, le_mul_of_one_le_left]

/-- An almost sure property of the points of `m` holds for both coordinates `m ⊗ m`-a.e. -/
theorem bpzWCR_ae_prod {m : Measure ℂ} [IsFiniteMeasure m] {s : Set ℂ} (h : ∀ᵐ x ∂m, x ∈ s) :
    ∀ᵐ p ∂ m.prod m , p.1 ∈ s ∧ p.2 ∈ s := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := m) (ν := m)).ae h
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := m) (ν := m)).ae h
  simp_all

/-- For a measure without atoms the diagonal is null for the product measure. -/
theorem bpzWCR_ae_prod_ne {m : Measure ℂ} [IsFiniteMeasure m] (hno : ∀ x, m {x} = 0) :
    ∀ᵐ p ∂ m.prod m , p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  simp_all

/-- Integrability of the Ward integrand on the product and the bound for its double integral. -/
theorem bpzWCR_integrable_double {z : ℂ} {m : Measure ℂ} [IsFiniteMeasure m] {k : ℂ → ℝ}
    (hkm : Measurable k) (hk0 : ∀ x, 0 ≤ k x) (hreg : ∀ᵐ x ∂m, x ∈ bpzRegular z)
    (hgi : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m)
    (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    Integrable (fun p  => bpzWCR_H z k ℓ v p.1 p.2) (m.prod m) ∧
      |∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m| ≤
        A * ((∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) * ∫ x, k x ∂m) := by
  have hki  := bpzWCR_integrable_k hkm hk0 hgi
  have hbi : Integrable (fun p : ℂ × ℂ => A / 2 * (_ * _ +
      _ * _)) _ :=
    ((hgi.mul_prod hki).add (hki.mul_prod hgi)).const_mul _
  have hbd : ∀ᵐ p ∂(m.prod m), ‖bpzWCR_H z k ℓ v p.1 p.2‖ ≤
      A / 2 * ((1 + ‖p.1 - z‖ ^ (-2 : ℝ)) * k p.1 * k p.2 +
        k p.1 * ((1 + ‖p.2 - z‖ ^ (-2 : ℝ)) * k p.2)) := by
    filter_upwards [bpzWCR_ae_prod hreg] with p hp
    rw [Real.norm_eq_abs]
    have hkk  := mul_nonneg (hk0 (p.1)) (hk0 (p.2))
    rw [bpzWCR_H_eq, abs_div, abs_two, abs_mul, abs_of_nonneg hkk]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hA _ hp.1 _ hp.2) hkk)
      zero_le_two).trans ?_
    nlinarith
  have hint : Integrable (fun p : ℂ × ℂ => bpzWCR_H z k ℓ v p.1 p.2) _ :=
    hbi.mono' (bpzWCR_H_measurable z hkm ..).aestronglyMeasurable hbd
  refine ⟨hint, ?_⟩
  rw [(integral_prod _ hint).symm,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi hbd).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hgi.mul_prod hki) (hki.mul_prod hgi),
    integral_prod_mul (f := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) (g := k),
    integral_prod_mul (f := k) (g := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x)]
  ring

/-- A combination of four integrable real functions, as a complex integral. -/
theorem bpzWCR_integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    ( ∫ a, f₁ a ∂μ  + Complex.I *  ∫ a, f₂ a ∂μ  -
        Complex.I *  ∫ a, f₃ a ∂μ  +  ∫ a, f₄ a ∂μ ) / 2 =
      ∫ a, ( f₁ a  + Complex.I *  f₂ a  - Complex.I *  f₃ a  +
         f₄ a ) / 2 ∂μ := by
  have i₁ : Integrable (fun a => ((f₁ a : ℝ) : ℂ)) μ := h₁.ofReal
  have i₂ : Integrable (fun a => Complex.I * ((f₂ a : ℝ) : ℂ)) μ := h₂.ofReal.const_mul _
  have i₃ : Integrable (fun a => Complex.I * ((f₃ a : ℝ) : ℂ)) μ := h₃.ofReal.const_mul _
  have i₄ : Integrable (fun a => ((f₄ a : ℝ) : ℂ)) μ := h₄.ofReal
  have i₁₂ : Integrable (fun a => _ + Complex.I * _) μ := i₁.add i₂
  have i₁₂₃ : Integrable (fun a => _ -
      Complex.I * _) μ := i₁₂.sub i₃
  simp [integral_div, integral_add i₁₂₃ i₄, integral_sub i₁₂ i₃, integral_add i₁ i₂, integral_const_mul, integral_complex_ofReal]

/-- The combination of four integrable real functions is integrable. -/
theorem bpzWCR_integrable_comb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) :
    Integrable (fun a => ( f₁ a  + Complex.I *  f₂ a  -
      Complex.I *  f₃ a  +  f₄ a ) / 2) μ := by
  have i₁ : Integrable (fun a => ((f₁ a : ℝ) : ℂ)) μ := h₁.ofReal
  have i₂ : Integrable (fun a => Complex.I * ((f₂ a : ℝ) : ℂ)) μ := h₂.ofReal.const_mul _
  have i₃ : Integrable (fun a => Complex.I * ((f₃ a : ℝ) : ℂ)) μ := h₃.ofReal.const_mul _
  have i₄ : Integrable (fun a => ((f₄ a : ℝ) : ℂ)) μ := h₄.ofReal
  fun_prop

/-- The integrand of the right side of the Ward identity, as a function of the measure. -/
def bpzWCR_F (k : ℂ → ℝ) (γ s : ℝ) (z : ℂ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    (m : Measure ℂ) : ℝ :=
  (s + 1) * ((∫ x, k x ∂m) ^ (-(s + 1) - 1) * (γ ^ 2 * ∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂m ∂m))

/-- The standing hypotheses of the Ward combination, for a weight `k` and a random measure `M`. -/
structure bpzWCR_Data {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (k : ℂ → ℝ) (z : ℂ) (s : ℝ) : Prop where
  meas : Measurable M
  fin : ∀ ω, IsFiniteMeasure (M ω)
  km : Measurable k
  nonneg : ∀ x, 0 ≤ k x
  s_nonneg : 0 ≤ s
  noAtoms : ∀ᵐ ω ∂P, ∀ x, M ω {x} = 0
  regular : ∀ᵐ ω ∂P, ∀ᵐ x ∂M ω, x ∈ bpzRegular z
  sing : ∀ᵐ ω ∂P, Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) (M ω)
  pos : ∀ᵐ ω ∂P, 0 < ∫ x, k x ∂M ω
  dom : Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-(s + 1)) *
    ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂M ω) P

/-- The algebra behind the domination of the Ward integrand in `ω`. -/
theorem bpzWCR_dom_alg {a b I G T A c γ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : b = a * I)
    (hT : |T| ≤ A * (G * I)) :
    |c * (a * (γ ^ 2 * T))| ≤ c * γ ^ 2 * A * (b * G) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg γ)]
  calc _ ≤ c * (a * (γ ^ 2 * (A * (G * I)))) := by gcongr
    _ = _ := by grind

/-- The integrand of the right side of the Ward identity is integrable, dominated by
`I^{-(s+1)} ∫ (1 + ‖x - z‖^{-2}) k dM`. -/
theorem bpzWCR_F_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    {k : ℂ → ℝ} {z : ℂ} {s : ℝ} (D : bpzWCR_Data P M k z s) (γ : ℝ) (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(ℓ (bpzG z x) - ℓ (bpzG z y)) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    Integrable (fun ω => bpzWCR_F k γ s z ℓ v (M ω)) P := by
  refine (D.dom.const_mul ((s + 1) * γ ^ 2 * A)).mono'
    (measurable_const.mul ((((measurable_integral_measure D.km).comp D.meas).pow_const _).mul
       (measurable_const.mul
         (bpz_measurable_double_integral D.meas D.fin D.meas D.fin _ (bpzWCR_H_measurable z D.km ..))))).aestronglyMeasurable ?_
  filter_upwards [D.regular, D.sing, D.pos] with ω hr hg hp
  have := D.fin ω
  rw [Real.norm_eq_abs]
  exact bpzWCR_dom_alg (by positivity) (by linarith [D.s_nonneg]) (by
      simp [← Real.rpow_add_one hp.ne'])
    (bpzWCR_integrable_double D.km D.nonneg hr hg ℓ v hA0 hA).2

/-- The algebra behind the identification of the combination with `J` and `D₂`. -/
theorem bpzWCR_alg2 (c a γ I T₁ T₂ T₃ T₄ : ℝ) (z D : ℂ)
    (h : (T₁ + Complex.I * T₂ - Complex.I * T₃ + T₄) / 2 =
      (I ^ 2 - z * (z - 1) * D ^ 2) / 4) :
    ((c * (a * (γ ^ 2 * T₁)) : ℝ) + Complex.I * (c * (a * (γ ^ 2 * T₂)) : ℝ) -
        Complex.I * (c * (a * (γ ^ 2 * T₃)) : ℝ) +
        (c * (a * (γ ^ 2 * T₄)) : ℝ)) / 2 =
      c * (γ ^ 2 / 4 : ℝ) *
        ((a * I ^ 2 : ℝ) - z * (z - 1) * (a * D ^ 2)) := by
  push_cast at h ⊢
  grind

/-- `I^{-s} = I^{-s-2} I²`. -/
theorem bpzWCR_rpow_neg_two {I : ℝ} (hI : 0 < I) (s : ℝ) :
    I ^ (-s) = I ^ (-s - 2) * I ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_add hI]
  ring_nf

/-- The combination of the four expectations, for abstract data. -/
theorem bpzWCR_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ}
    {k : ℂ → ℝ} {z : ℂ} {s γ : ℝ} (D : bpzWCR_Data P M k z s) (hγ : γ ≠ 0) (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ( ∫ ω, bpzWCR_F k γ s z Complex.reCLM 1 (M ω) ∂P  +
        Complex.I *  ∫ ω, bpzWCR_F k γ s z Complex.imCLM 1 (M ω) ∂P  -
        Complex.I *  ∫ ω, bpzWCR_F k γ s z Complex.reCLM Complex.I (M ω) ∂P  +
         ∫ ω, bpzWCR_F k γ s z Complex.imCLM Complex.I (M ω) ∂P ) / 2 =
      (s + 1 : ℝ) * (γ ^ 2 / 4 : ℝ) *
        ( ∫ ω, (∫ x, k x ∂M ω) ^ (-s) ∂P  -
          z * (z - 1) * ∫ ω, ((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) *
            (∫ x,  k x  / (z - x) ∂M ω) ^ 2 ∂P) := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM 1
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM 1
  obtain ⟨A₃, hA₃0, hA₃⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM Complex.I
  obtain ⟨A₄, hA₄0, hA₄⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM Complex.I
  have F₁ := bpzWCR_F_integrable D γ Complex.reCLM 1 hA₁0 hA₁
  have F₂ := bpzWCR_F_integrable D γ Complex.imCLM 1 hA₂0 hA₂
  have F₃ := bpzWCR_F_integrable D γ Complex.reCLM Complex.I hA₃0 hA₃
  have F₄ := bpzWCR_F_integrable D γ Complex.imCLM Complex.I hA₄0 hA₄
  have hae : ∀ᵐ ω ∂P, ((bpzWCR_F k γ s z Complex.reCLM 1 (M ω) : ℝ) + Complex.I * (bpzWCR_F k γ s z Complex.imCLM 1 (M ω) : ℝ) - Complex.I * (bpzWCR_F k γ s z Complex.reCLM Complex.I (M ω) : ℝ) + (bpzWCR_F k γ s z Complex.imCLM Complex.I (M ω) : ℝ)) / 2 = (s + 1 : ℝ) * (γ ^ 2 / 4 : ℝ) * (((∫ x, k x ∂M ω) ^ (-s) : ℝ) - z * (z - 1) * (((∫ x, k x ∂M ω) ^ (-s - 2) : ℝ) * (∫ x, (k x) / (z - x) ∂M ω) ^ 2)) := by
      obtain ⟨A₁, hA₁0, hA₁⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM 1
      obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM 1
      obtain ⟨A₃, hA₃0, hA₃⟩ := bpz_g_kern_bound hz0 hz1 Complex.reCLM Complex.I
      obtain ⟨A₄, hA₄0, hA₄⟩ := bpz_g_kern_bound hz0 hz1 Complex.imCLM Complex.I
      filter_upwards [D.noAtoms, D.regular, D.sing, D.pos] with ω hno hr hg hp
      have := D.fin ω
      unfold bpzWCR_F
      rw [show -(s + 1) - 1 = -s - 2 by ring, bpzWCR_rpow_neg_two hp s]
      exact bpzWCR_alg2 _ _ _ _ _ _ _ _ _ _ (by
          have hki := (bpzWCR_integrable_k D.km D.nonneg hg)
          have hdi := (show Integrable (fun x => (k x : ℂ) / (z - x)) _ by
              refine hg.mono' ((Complex.measurable_ofReal.comp D.km).div
                (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
              filter_upwards [hr] with x hx
              have ht := (D.nonneg x)
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht, norm_sub_rev ..,
                Real.rpow_neg (by positivity), Real.rpow_two]
              calc _ = ‖x - z‖⁻¹ * (k x) := by ring
                _ ≤ _ :=
                    mul_le_mul_of_nonneg_right (by
                  rw [← inv_pow]
                  nlinarith) ht)
          have h₁ := (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.reCLM 1 hA₁0 hA₁).1
          have h₂ := (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.imCLM 1 hA₂0 hA₂).1
          have h₃ := (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.reCLM Complex.I hA₃0 hA₃).1
          have h₄ := (bpzWCR_integrable_double D.km D.nonneg hr hg Complex.imCLM Complex.I hA₄0 hA₄).1
          have e : ∀ (ℓ : _) (v : ℂ),
              Integrable _ _ →
              ∫ x, ∫ y, bpzWCR_H z k ℓ v x y ∂(M ω) ∂(M ω) =
                ∫ p , bpzWCR_H z k ℓ v p.1 p.2 ∂((M ω).prod _) := fun ℓ v h =>
            (integral_prod (fun p : ℂ × ℂ => bpzWCR_H z k ℓ v p.1 p.2) h).symm
          rw [e _ _ h₁, e _ _ h₂, e _ _ h₃, e _ _ h₄, bpzWCR_integral_comb h₁ h₂ h₃ h₄]
          have j₁ : Integrable (fun p : ℂ × ℂ => (k p.1 : ℂ) * (k p.2 : ℂ)) _ :=
            hki.ofReal.mul_prod hki.ofReal
          have j₂ : Integrable (fun p : ℂ × ℂ => z * (z - 1) *
              (_ * _)) _ :=
            (hdi.mul_prod hdi).const_mul _
          rw [integral_congr_ae (by
              filter_upwards [bpzWCR_ae_prod hr, bpzWCR_ae_prod_ne hno] with p hp hne
              exact bpzWCR_pointwise k hne hp.1.2.2 hp.2.2.2), integral_div, integral_sub j₁ j₂, integral_const_mul,
            integral_prod_mul (f := fun x => (k x : ℂ)) (g := fun x => (k x : ℂ)),
            integral_prod_mul (f := fun x => (k x : ℂ) / (z - x)) (g := fun x => (k x : ℂ) / (z - x)),
            integral_complex_ofReal]
          ring)
  have hs1 : ((s + 1 : ℝ) : ℂ) ≠ 0 := by
    have := D.s_nonneg
    exact_mod_cast (by positivity : (s + 1 : ℝ) ≠ 0)
  have hJc : Integrable (fun ω => ((_ ^ (-s) : ℝ) : ℂ)) P :=
    (show Integrable (fun ω => (∫ x, k x ∂M ω) ^ (-s)) P by
      refine D.dom.mono' (((measurable_integral_measure D.km).comp D.meas).pow_const _
        ).aestronglyMeasurable ?_
      filter_upwards [D.sing, D.pos] with ω hg hp
      rw [Real.norm_of_nonneg (by positivity), show (∫ x, k x ∂M ω) ^ (-s) =
        (∫ x, k x ∂M ω) ^ (-(s + 1)) * ∫ x, k x ∂M ω by
          simp [← Real.rpow_add_one hp.ne']]
      exact mul_le_mul_of_nonneg_left (by
          refine integral_mono (bpzWCR_integrable_k D.km D.nonneg hg) hg fun x => ?_
          have h : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
          exact le_mul_of_one_le_left (D.nonneg x) (by linarith))
        (by positivity)).ofReal
  rw [bpzWCR_integral_comb F₁ F₂ F₃ F₄, integral_congr_ae hae, integral_const_mul,
    integral_sub hJc (by
      refine (hJc.sub ((bpzWCR_integrable_comb F₁ F₂ F₃ F₄).div_const (((s + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ)))).congr ?_
      filter_upwards [hae] with ω hω
      simp_all), integral_const_mul, integral_complex_ofReal]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hχ : χ = γ / 2 ∨ χ = 2 / γ)

include hγ hχ

/-- **The BPZ equation** (proof of `DOZZ.degenerateFourPoint_BPZ`): for either degenerate
insertion, the reduced function `T` satisfies the Wirtinger form of the Gauss equation with the
parameters of [KRV, (defabcfirst)]. -/
theorem degenerateFourPoint_BPZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {μ : ℝ} (hγ₂ : γ < 2) (hμ : 0 < μ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ + χ < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    IsRealGaussSolution
      (gaussParameterA γ χ α₁ α₂ α₃)
      (gaussParameterB γ χ α₁ α₂ α₃)
      (gaussParameterC γ χ α₁)
       fun z => fourPointT P M γ μ (-χ) α₁ α₂ α₃ z  := by
  obtain ⟨N, hNm, hNfin, hMN⟩ := equatorGFF_GMC_measurable_version hX hγ hγ₂ hM
  rw [funext (bpz_fourPointT_congr P hMN μ _)]
  have hM := (bpz_isGMCOf_congr hM hNfin hMN)
  have hχpos : 0 < χ := by
    bound
  have ha1 : γ * χ / 2 ≤ 1 := by
    rcases hχ with rfl | rfl
    · nlinarith
    grind
  have hspos : 0 < fourPointSExp γ (-χ) α₁ α₂ α₃ := by
    unfold fourPointSExp
    apply div_pos <;> grind
  obtain ⟨hC2, hW⟩ := (show ContDiffOn ℝ 2 (fourPointT P N γ μ (-χ) α₁ α₂ α₃) {z  | z ≠ 0 ∧ z ≠ 1} ∧ ∀ z ∈ {z  | z ≠ 0 ∧ z ≠ 1}, wirtingerZ (fun w => (fourPointT P N γ μ (-χ) α₁ α₂ α₃ w : ℂ)) z = ((2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ * Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) : ℝ) : ℂ) * bpzWirtL (∫ ω, bpzMomField1 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z ∂P) ∧ wirtingerZ (wirtingerZ fun w => (fourPointT P N γ μ (-χ) α₁ α₂ α₃ w : ℂ)) z = ((2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ * Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) : ℝ) : ℂ) * bpzWirt2L (∫ ω, bpzMomField2 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z ∂P) by
      set s := fourPointSExp γ _ α₁ α₂ α₃ with hs_def
      set K : ℝ := 2 * μ ^ (-s) / γ * Real.Gamma s with hK
      set F0 : ℂ → ℝ := fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (N ω) z ^ (-s) ∂P with hF0
      set F1 : ℂ → ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0
        (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z ∂P with hF1
      set F2 : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField2 (γ * χ / 2) s 0
        (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z ∂P with hF2
      set U : Set ℂ := {z  | z ≠ 0 ∧ z ≠ 1} with hU
      have hUo : IsOpen U := bpz_isOpen_regularPlane
      obtain ⟨hd1, hd2⟩ := bpz_hasFDerivAt_moments P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃ hspos
      have hTd : ∀ z ∈ U, HasFDerivAt (fourPointT P N γ μ (-χ) α₁ α₂ α₃) (K • F1 z) z := by
        intro z hz
        refine ((hd1 z hz).const_mul K).congr_of_eventuallyEq ?_
        filter_upwards [hUo.mem_nhds hz] with w hw using (fun z hz =>
    bpz_fourPointT_eq_moment P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ μ hz.1 hz.2 : ∀ z ∈ U, fourPointT P N γ μ _ α₁ α₂ α₃ z = K * F0 z) w hw
      have hD : ∀ z ∈ U, HasFDerivAt (fun w => K • F1 w) (K • F2 z) z := fun z hz =>
        (hd2 z hz).const_smul K
      refine ⟨by
          have hd2 : ∀ w _, HasFDerivAt (fderiv ℝ (fourPointT P N γ μ (-χ) α₁ α₂ α₃)) ((fun w => K • F2 w) w) w := fun w hw =>
            (hD w hw).congr_of_eventuallyEq ((fun w hw => by
        filter_upwards [hUo.mem_nhds hw] with y hy using (hTd y hy).fderiv : ∀ w ∈ U, fderiv ℝ (fourPointT P N γ μ (-χ) α₁ α₂ α₃) =ᶠ[𝓝 w] (fun w => K • F1 w)) w hw)
          have h2' : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fourPointT P N γ μ (-χ) α₁ α₂ α₃) U := by
            rw [contDiffOn_succ_iff_fderiv_of_isOpen hUo]
            exact ⟨fun w hw => (hTd w hw).differentiableAt.differentiableWithinAt,
              fun h => absurd h (by simp), by
                have h0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fderiv ℝ fun z => fourPointT P N γ μ (-χ) α₁ α₂ α₃ z) U := by
                  rw [contDiffOn_succ_iff_fderiv_of_isOpen hUo]
                  refine ⟨fun w hw => (hd2 w hw).differentiableAt.differentiableWithinAt,
                    fun h => absurd h (by simp), ?_⟩
                  rw [contDiffOn_zero]
                  exact ((bpz_continuousOn_momField2 P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃ hspos.le).const_smul K).congr fun w hw => (hd2 w hw).fderiv
                assumption⟩
          assumption, fun z hz => ⟨?_, ?_⟩⟩
      · rw [bpz_wirtingerZ_ofReal (hTd z hz), bpzWirtL_apply]
        simp
        ring
      · rw [bpz_wirtingerZ_wirtingerZ_ofReal hUo hz hTd (hD z hz), bpzWirt2L_apply]
        simp
        ring)
  refine ⟨hC2, fun z hz => ?_⟩
  obtain ⟨hW1, hW2⟩ := hW z hz
  obtain ⟨-, hE1⟩ := (show Integrable (fun ω => bpzMomField1 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z) P ∧ bpzWirtL (∫ ω, bpzMomField1 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (N ω) z ∂P) = -(((fourPointSExp γ (-χ) α₁ α₂ α₃) * (γ * χ / 2) : ℝ) : ℂ) * bpzMomE1 P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z by
      have hint := bpzWM_integrable_momField1 P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃ hspos.le hz.1 hz.2
      refine ⟨hint, ?_⟩
      rw [← ContinuousLinearMap.integral_comp_comm bpzWirtL hint, integral_congr_ae (by
          filter_upwards [bpzWM_good_ae P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃ hz.1 hz.2]
            with ω hω
          exact bpzWM_wirtL_momField1 hω.1 (fourPointSExp γ (-χ) α₁ α₂ α₃)), integral_const_mul]
      rfl)
  obtain ⟨-, hD⟩ := bpz_wirt2L_momField2_zero P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃
    hspos.le hz.1 hz.2
  have hL := bpz_wardLHS_combination P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ hspos.le hz.1 hz.2
  simp only [fun ℓ =>
(show ∀ (v : ℂ), bpzWardLHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z ℓ v = bpzWardRHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z ℓ v by
      intro v
      obtain ⟨A₁, hA₁0, hA₁⟩ := bpzWardG_fderiv_bound_trunc (γ := γ) (χ := χ) (α₁ := α₁)
        (α₂ := α₂) hz.1 hz.2 ℓ v
      obtain ⟨A₂, hA₂0, hA₂⟩ := bpzWardG_kern_bound_trunc hz.1 hz.2 ℓ v
      refine bpz_fourPoint_ward_extend P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ hspos.le hz.1 hz.2
        (φ := fun x => ℓ _) (φn := fun n x => ℓ _)
        (fun n => (ℓ.contDiff.comp ((contDiff_bpzG_mul_cutoff (z := z) n).of_le (by simp)))) (fun n => ((hasCompactSupport_bpzCut (z := z) (Nat.cast_add_one_pos n)).mono' (bpzWardG_support_subset z n ℓ)))
        (fun n => ((closure_minimal (bpzWardG_support_subset z n ℓ) (isClosed_tsupport _)).trans
                    (tsupport_bpzCut_subset_reg (z := z) (Nat.cast_add_one_pos n)))) (bpzWardG_measurable z ℓ)
        (fun x => bpzWardG_eventually_eq z ℓ) v (A := A₁ + A₂) ?_ ?_
      · intro n x hx
        refine (hA₁ n x hx).trans ?_
        have h1 : 0 ≤ 1 + ‖x - z‖ ^ (-2 : ℝ) := by positivity
        have h2 := bpzTildeWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) z x
        bound
      · intro n x hx y hy
        refine (hA₂ n x hx y hy).trans ?_
        bound)] at hL
  refine bpz_gauss_of_ward hγ hχ hz.1 hz.2 (bpz_fourPointT_eq_moment P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ μ hz.1 hz.2) ?_ ?_ (hL.symm.trans (show ((bpzWardRHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z Complex.reCLM 1 : ℂ) + Complex.I * (bpzWardRHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z Complex.imCLM 1 : ℂ) - Complex.I * (bpzWardRHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z Complex.reCLM Complex.I : ℂ) + (bpzWardRHS P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z Complex.imCLM Complex.I : ℂ)) / 2 = (((fourPointSExp γ (-χ) α₁ α₂ α₃) + 1 : ℝ) : ℂ) * ((γ ^ 2 / 4 : ℝ) : ℂ) * ((bpzMomJ P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z : ℂ) - z * (z - 1) * bpzMomD2 P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z) by
      have hq1 : 1 ≤ (fourPointSExp γ (-χ) α₁ α₂ α₃) + 1 := by linarith
      have hgood := bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ₂ N hM
        hχpos hα₁ hα₂ hα₃ hq1 hz.1 hz.2
      have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
      have hk0 := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
      exact bpzWCR_main ({ meas := hNm
                           fin := hM.1
                           km := hkm
                           nonneg := hk0
                           s_nonneg := hspos.le
                           noAtoms := gmc_noAtoms_ae hX hγ hγ₂ hM hNm
                           regular := bpz_ae_regular P X hX hγ hγ₂ N hM z
                           sing := hgood.mono fun ω h => h.1
                           pos := by
                             filter_upwards [hgood] with ω h
                             obtain ⟨-, hpos, hfin⟩ := h
                             rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0)
                               hkm.aestronglyMeasurable]
                             exact ENNReal.toReal_pos hpos.ne' hfin.ne
                           dom := (bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ₂ N hM
                        hNm hχpos hα₁ hα₂ hα₃ hq1 hz.1 hz.2) }) hγ.ne' hz.1 hz.2))
  · rw [hW1, hE1]
    push_cast
    ring
  · rw [hW2, hD]
    push_cast
    ring

end DOZZ.Proofs
