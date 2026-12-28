module

public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.Fusion.OneRootedTaylor
public import DOZZ.FourPoint.BPZ.MomentLimitB
import DOZZ.FourPoint.Reflected.FreezingInput
import DOZZ.FourPoint.BPZ.SoftLimitC
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DOZZ.FourPoint.Fusion.RootOnlySmallBall
public import DOZZ.FourPoint.BPZ.FourPointWardExt
public import DOZZ.FourPoint.BPZ.MomentLimitA
public import DOZZ.FourPoint.BPZ.SoftUniform
public import DOZZ.FourPoint.BPZ.SoftLimitB
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- Elementary inequality behind `t^{-1} ≤ 1 + t^{-2}`. -/
theorem bpzWM_aux_ineq {u v : ℝ} (hu : 0 ≤ u) : u * v ≤ (1 + v ^ 2) * u := by
  have h := mul_nonneg hu (sq_nonneg (v - 1 / 2))
  linarith

/-- Off the root, `w |x − z|^{2a−1} ≤ (1 + |x − z|^{-2}) k` for `k = |x − z|^{2a} w`. -/
theorem bpzWM_w1_le {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hw0 : ∀ x, 0 ≤ w x)
    (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x) {x : ℂ} (hx : x ≠ z) :
    w x * ‖x - z‖ ^ (2 * a - 1) ≤ (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x := by
  have ht : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [hk x, show ‖x - z‖ ^ (2 * a - 1) = ‖x - z‖ ^ (2 * a) * ‖x - z‖⁻¹ by grind [Real.rpow_sub_one], show ‖x - z‖ ^ (-2 : ℝ) =  ‖x - z‖⁻¹  ^ 2 by simp]
  exact Eq.trans_le (by ring) (bpzWM_aux_ineq (mul_nonneg (by positivity) (hw0 x)))

/-- Off the root, `w |x − z|^{2a−2} = |x − z|^{-2} k` for `k = |x − z|^{2a} w`. -/
theorem bpzWM_w2_eq {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x)
    {x : ℂ} (hx : x ≠ z) : w x * ‖x - z‖ ^ (2 * a - 2) = ‖x - z‖ ^ (-2 : ℝ) * k x := by
  rw [hk x, show 2 * a - 2 = 2 * a +  -2  by ring, Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  ring

/-- The root weight `k = |x − z|^{2a} w` is nonnegative. -/
theorem bpzWM_k_nonneg {a : ℝ} {w k : ℂ → ℝ} {z : ℂ} (hw0 : ∀ x, 0 ≤ w x)
    (hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x) (x : ℂ) : 0 ≤ k x := by
  rw [hk x]
  bound

/-- The hypotheses of the pathwise estimates: `a ∈ (0, 1]`, a nonnegative measurable weight `w`,
the root weight `k = |x − z|^{2a} w`, and a measure `m` without atom at `z` for which the singular
weight `(1 + |x − z|^{-2}) k` is integrable. -/
structure BPZWMData (a : ℝ) (w k : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  hw : Measurable w
  hw0 : ∀ x, 0 ≤ w x
  hk : ∀ x, k x = ‖x - z‖ ^ (2 * a) * w x
  hz : m {z} = 0
  hg : Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) m

variable {a : ℝ} {w k : ℂ → ℝ} {m : Measure ℂ} {z : ℂ}

/-- `w |x − z|^{2a−1}` is integrable. -/
theorem bpzWM_integrable_w1 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m := by
  refine H.hg.mono' (H.hw.mul
    (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (by positivity))]
  exact bpzWM_w1_le H.hw0 H.hk hx

/-- `w |x − z|^{2a−2}` is integrable. -/
theorem bpzWM_integrable_w2 (H : BPZWMData a w k m z) :
    Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m := by
  refine H.hg.mono' (H.hw.mul
    (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (H.hw0 x) (by positivity)),
    bpzWM_w2_eq H.hk hx]
  have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
  linarith

/-- The root weight `k = |x − z|^{2a} w` is measurable. -/
theorem bpzWM_measurable_k (H : BPZWMData a w k m z) : Measurable k := by
  rw [funext H.hk]
  exact ((measurable_id.sub measurable_const).norm.pow_const _).mul H.hw

/-- `w |x − z|^{2a} = k`. -/
theorem bpzWM_w0_eq (H : BPZWMData a w k m z) (x : ℂ) : w x * ‖x - z‖ ^ (2 * a) = k x := by
  rw [H.hk x, mul_comm]

/-- `∫ w |x − z|^{2a−1} ≤ ∫ (1 + |x − z|^{-2}) k`. -/
theorem bpzWM_n1_le (H : BPZWMData a w k m z) :
    ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m ≤ ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  refine integral_mono_ae (bpzWM_integrable_w1 H) H.hg ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  exact bpzWM_w1_le H.hw0 H.hk hx

/-- `∫ w |x − z|^{2a−2} ≤ ∫ (1 + |x − z|^{-2}) k`. -/
theorem bpzWM_n2_le (H : BPZWMData a w k m z) :
    ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m ≤ ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m := by
  refine integral_mono_ae (bpzWM_integrable_w2 H) H.hg ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  rw [bpzWM_w2_eq H.hk hx]
  have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
  linarith

/-- The softened mass at `ε = 0` is `∫ k`. -/
theorem bpzWM_softMassReal_eq (H : BPZWMData a w k m z) :
    bpzSoftMassReal a 0 w m z = ∫ x, k x ∂m := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [bpz_normSq_rpow_eq, H.hk x]

/-- Cauchy–Schwarz: `(∫ w t^{2a−1})² ≤ I ∫ w t^{2a−2}`, with `I = ∫ k`. -/
theorem bpzWM_cauchySchwarz (H : BPZWMData a w k m z) :
    (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 ≤
      (∫ x, k x ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  have h := bpz_near_cauchySchwarz H.hw H.hw0 H.hz ((show Integrable k m by
      refine H.hg.mono' (bpzWM_measurable_k H).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hk0 := bpzWM_k_nonneg H.hw0 H.hk x
      rw [Real.norm_of_nonneg hk0]
      calc k x ≤ k x + ‖x - z‖ ^ (-2 : ℝ) * k x :=
            le_add_of_nonneg_right (by positivity)
        _ = (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x := by ring).congr (Eventually.of_forall fun x => (bpzWM_w0_eq H x).symm))
    (bpzWM_integrable_w2 H)
  grind [bpzWM_w0_eq]

/-- The first derivative mass is bounded by `2a ∫ w t^{2a−1}`. -/
theorem bpzWM_norm_deriv_le (H : BPZWMData a w k m z) :
    ‖bpzSoftMassDeriv a 0 w m z‖ ≤ 2 * a * ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m :=
  norm_bpzSoftMassDeriv_le_near H.ha H.ha1 H.hw0 H.hz (bpzWM_integrable_w1 H)

/-- The square of the first derivative mass is bounded by `4a² I ∫ (1 + t^{-2}) k`. -/
theorem bpzWM_norm_deriv_sq_le (H : BPZWMData a w k m z) :
    ‖bpzSoftMassDeriv a 0 w m z‖ ^ 2 ≤
      4 * a ^ 2 * ((∫ x, k x ∂m) * ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x ∂m) := by
  have hcs := bpzWM_cauchySchwarz H
  have hn2 := bpzWM_n2_le H
  have hI : 0 ≤ ∫ x, k x ∂m := integral_nonneg (bpzWM_k_nonneg H.hw0 H.hk)
  calc _ ≤ 4 * a ^ 2 * (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (bpzWM_norm_deriv_le H) 2).trans_eq (by ring)
    _ ≤ 4 * a ^ 2 * ((∫ x, k x ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m) := by gcongr
    _ ≤ _ := by gcongr

/-- `|x − z|^{2a} w = k`, in the form produced by the Wirtinger computations. -/
theorem bpzWM_normSq_eq (H : BPZWMData a w k m z) (x : ℂ) :
    Complex.normSq (x - z) ^ a * w x = k x := by
  rw [H.hk x, bpz_normSq_rpow_eq]

/-- The Wirtinger combination of the first derivative mass is `a ∫ k/(z − x)`. -/
theorem bpzWM_wirtL_deriv (H : BPZWMData a w k m z) :
    bpzWirtL (bpzSoftMassDeriv a 0 w m z) = a * ∫ x,  k x  / (z - x) ∂m := by
  rw [show bpzWirtL _ = (a : ℂ) * ∫ x, ((Complex.normSq _ ^ a * w x : ℝ) : ℂ) / (z - x) ∂m by
      unfold bpzSoftMassDeriv
      rw [← ContinuousLinearMap.integral_comp_comm bpzWirtL
        (bpz_integrable_softDeriv_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w1 H)), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
      rw [map_smul, Complex.real_smul, bpzWirtL_apply, bpzSoftDeriv_wirtinger_zero (a := a) _ _ hx]
      push_cast
      ring]
  simp only [bpzWM_normSq_eq H]

/-- The Wirtinger combination of the first moment field. -/
theorem bpzWM_wirtL_momField1 (H : BPZWMData a w k m z) (s : ℝ) :
    bpzWirtL (bpzMomField1 a s 0 w w m z) = -(s * a : ℝ) *
      (((∫ x, k x ∂m) ^ (-s - 1) : ℝ) * ∫ x,  k x  / (z - x) ∂m) := by
  unfold bpzMomField1
  grind [map_smul, Complex.real_smul, bpzWM_wirtL_deriv, bpzWM_softMassReal_eq, Complex.ofReal_mul, Complex.ofReal_neg]

/-- The second Wirtinger combination of the second moment field. -/
theorem bpzWM_wirt2L_momField2 (H : BPZWMData a w k m z) (s : ℝ) :
    bpzWirt2L (bpzMomField2 a s 0 w w m z) =
      (s * (s + 1) * a ^ 2 : ℝ) * (((∫ x, k x ∂m) ^ (-s - 2) : ℝ) *
        (∫ x,  k x  / (z - x) ∂m) ^ 2) -
      (s * a * (a - 1) : ℝ) * (((∫ x, k x ∂m) ^ (-s - 1) : ℝ) *
        ∫ x,  k x  / (z - x) ^ 2 ∂m) := by
  unfold bpzMomField2
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, bpzWirt2L_smulRight,
    bpzWM_wirtL_deriv H, show bpzWirt2L _ = (a * (a - 1) : ℝ) * ∫ x, (k x : ℝ) / (z - x) ^ 2 ∂m by
      rw [show bpzWirt2L _ = ((a * (a - 1) : ℝ) : ℂ) * ∫ x, ((Complex.normSq (x - z) ^ a * w x : ℝ) : ℂ) / (z - x) ^ 2 ∂m by
          unfold bpzSoftMassDeriv2
          rw [← ContinuousLinearMap.integral_comp_comm bpzWirt2L
            (bpz_integrable_softDeriv2_zero H.ha H.ha1 H.hw H.hw0 H.hz (bpzWM_integrable_w2 H)), ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
          have hw2 := bpzSoftDeriv2_wirtinger_zero (a := a) _ _ hx
          rw [map_smul, Complex.real_smul, bpzWirt2L_apply, show bpzSoftDeriv2 a _ x z Complex.I _ = bpzSoftDeriv2 a (0 : ℝ) x z (1 : ℂ) Complex.I by
              grind [bpzSoftDeriv2_apply]]
          push_cast at hw2 ⊢
          grind]
      simp only [bpzWM_normSq_eq H], bpzWM_softMassReal_eq H]
  grind [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]

/-- `|∫ k/(z − x)| ≤ ∫ w |x − z|^{2a−1}`. -/
theorem bpzWM_norm_J1_le (H : BPZWMData a w k m z) :
    ‖∫ x,  k x  / (z - x) ∂m‖ ≤ ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w1 H) ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  have h := bpz_norm_div_root_pow a 1 (H.hw0 x) hx
  grind [bpzWM_normSq_eq]

/-- `|∫ k/(z − x)²| ≤ ∫ w |x − z|^{2a−2}`. -/
theorem bpzWM_norm_J2_le (H : BPZWMData a w k m z) :
    ‖∫ x,  k x  / (z - x) ^ 2 ∂m‖ ≤ ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  refine norm_integral_le_of_norm_le (bpzWM_integrable_w2 H) ?_
  filter_upwards [bpz_ae_ne_of_atom H.hz] with x hx
  have h := bpz_norm_div_root_pow a 2 (H.hw0 x) hx
  grind [bpzWM_normSq_eq]

/-- Almost surely the pathwise hypotheses hold for the four-point weight, and the four-point
mass is positive. -/
theorem bpzWM_good_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, BPZWMData (γ * χ / 2) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (M ω) z ∧
      0 < ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω := by
  filter_upwards [gmc_noAtoms_ae hX hγ hγ2 hM hMm,
    bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM hχ hα₁ hα₂
      hα₃ (le_refl 1) hz0 hz1] with ω hat ⟨hgi, hpos, hfin⟩
  refine ⟨⟨by positivity, ha1, measurable_bpzBaseWeight, bpzBaseWeight_nonneg, fun x => ?_, hat z, hgi⟩, ?_⟩
  · grind [bpzSoftWeight_zero_norm]
  · have h := bpzSoftI_eq_toReal (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 (M ω) z
    grind [bpzSoftI_eq_integral, ENNReal.toReal_pos, hfin.ne]

/-- The first moment field of the four-point mass is integrable. -/
theorem bpzWM_integrable_momField1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
  refine Integrable.mono' ((bpz_singular_dom_integrable    P X hX hγ hγ2 M hM
                 hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1).const_mul (2 * (γ * χ / 2) * s))
    (bpz_stronglyMeasurable_momField1 hMm _ s 0 measurable_bpzBaseWeight
      measurable_bpzBaseWeight z).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
    with ω ⟨H, hI⟩
  unfold bpzMomField1
  rw [bpzWM_softMassReal_eq H, show -(s + 1) = -s - 1 by ring, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((bpzWM_norm_deriv_le H).trans
                          (mul_le_mul_of_nonneg_left (bpzWM_n1_le H) (by positivity))) (by positivity)).trans_eq (by ring)

/-- The second moment field of the four-point mass is integrable. -/
theorem bpzWM_integrable_momField2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := by
  refine Integrable.mono'
    ((bpz_singular_dom_integrable    P X hX hγ hγ2 M hM
hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1).const_mul (4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
      s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))))
    (bpz_stronglyMeasurable_momField2 hMm _ s 0 measurable_bpzBaseWeight
      measurable_bpzBaseWeight z).aestronglyMeasurable ?_
  filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
    with ω ⟨H, hI⟩
  unfold bpzMomField2
  rw [bpzWM_softMassReal_eq H]
  have hDD := bpzWM_norm_deriv_sq_le H
  set I : ℝ := ∫ x, (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) x ∂ M ω  with hIdef
  set G : ℝ := ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) x ∂ M ω  with hGdef
  set D : ℂ →L[ℝ] ℝ := bpzSoftMassDeriv .. with hD
  set D2 : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := bpzSoftMassDeriv2 .. with hD2def
  have hpow : I ^ (-s - 2) * I = I ^ (-s - 1) := by
    have := bpzRpow_pred_mul hI (-s - 1)
    grind
  have hc : 0 ≤ s * (s + 1) * I ^ (-s - 2) := mul_nonneg (by positivity) (by positivity)
  rw [show -(s + 1) = -s - 1 by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg hI.le _), ContinuousLinearMap.norm_smulRight_apply]
  calc s * (s + 1) * I ^ (-s - 2) * (‖D‖ * ‖D‖) + s * I ^ (-s - 1) * ‖D2‖
      ≤ s * (s + 1) * I ^ (-s - 2) * (4 * (γ * χ / 2) ^ 2 * (I * G)) +
        s * I ^ (-s - 1) * ((4 * (γ * χ / 2) * (1 -  γ * χ / 2 ) + 2 * (γ * χ / 2)) * G) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc)
          (mul_le_mul_of_nonneg_left ((norm_bpzSoftMassDeriv2_le_near  H.ha H.ha1 H.hw0 H.hz
                               (bpzWM_integrable_w2 H)).trans (mul_le_mul_of_nonneg_left (bpzWM_n2_le H) (by
                                    positivity))) (by positivity))
    _ = _ := by grind

/-- `I^{-s-2} (∫ k/(z − x))²` is integrable. -/
theorem bpzWM_integrable_T2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 2) : ℝ) *
        (∫ x,  bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x  / (z - x) ∂M ω) ^ 2) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine Integrable.mono' (bpz_singular_dom_integrable    P X hX hγ hγ2 M hM
                hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1) ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
                                                                   (((bpz_stronglyMeasurable_integral_measure 
                                                                       (by fun_prop)).measurable.comp hMm).pow_const 2)).aestronglyMeasurable ?_
  · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
      with ω ⟨H, hI⟩
    set I : ℝ := ∫ x, (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) x ∂ M ω  with hIdef
    set G : ℝ := ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) x ∂ M ω  with hGdef
    have hpow : I ^ (-s - 2) * I = I ^ (-s - 1) := by
      have := bpzRpow_pred_mul hI (-s - 1)
      grind
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show -(s + 1) = -s - 1 by ring]
    exact (mul_le_mul_of_nonneg_left (calc _
                                         ≤ _ :=
                                           pow_le_pow_left₀ (norm_nonneg _) (bpzWM_norm_J1_le H) 2
                                       _ ≤ _ := (bpzWM_cauchySchwarz H).trans (mul_le_mul_of_nonneg_left (bpzWM_n2_le H) hI.le)) (by positivity)).trans_eq (by grind)

/-- `I^{-s-1} ∫ k/(z − x)²` is integrable. -/
theorem bpzWM_integrable_T1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω =>
      ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-s - 1) : ℝ) *
        ∫ x, (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) / (z - x) ^ 2 ∂M ω) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine Integrable.mono' (bpz_singular_dom_integrable    P X hX hγ hγ2 M hM
                hMm hχ hα₁ hα₂ hα₃ (q := s + 1) (by linarith) hz0 hz1) ((Complex.measurable_ofReal.comp (((measurable_integral_measure hkm).comp hMm).pow_const _)).mul
                                                                   ((bpz_stronglyMeasurable_integral_measure 
                                                                      (by fun_prop)).measurable.comp hMm)).aestronglyMeasurable ?_
  · filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
      with ω ⟨H, hI⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show -(s + 1) = -s - 1 by ring]
    exact mul_le_mul_of_nonneg_left ((bpzWM_norm_J2_le H).trans (bpzWM_n2_le H))
      (by positivity)

/-- **The Wirtinger combination of the expected second moment field.** The second moment field
`s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I` of the four-point mass is integrable, and the second
Wirtinger combination of its expectation is `s(s+1) a² D₂ − s a (a − 1) D₁`. -/
theorem bpz_wirt2L_momField2_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Integrable (fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
    bpzWirt2L (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) =
      (s * (s + 1) * (γ * χ / 2) ^ 2 : ℝ) * bpzMomD2 P M γ χ α₁ α₂ α₃ s z -
        (s * (γ * χ / 2) * (γ * χ / 2 - 1) : ℝ) * bpzMomD1 P M γ χ α₁ α₂ α₃ s z := by
  have hint := bpzWM_integrable_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  refine ⟨hint, ?_⟩
  rw [← ContinuousLinearMap.integral_comp_comm bpzWirt2L hint, integral_congr_ae (by
      filter_upwards [bpzWM_good_ae P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hz0 hz1]
        with ω hω
      exact bpzWM_wirt2L_momField2 hω.1 s), integral_sub ((bpzWM_integrable_T2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).const_mul _) ((bpzWM_integrable_T1 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

end DOZZ.Proofs

end
