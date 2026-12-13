module

public import NearlyMinimax.ResponseOperators
public import NearlyMinimax.PairDesignMeasure

@[expose] public section

/-! Pair pilot assumptions and construction from two scalar pilot fields. -/
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

def PilotFields.test {Ω W H : Type*} [MeasurableSpace W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Measure W} (η : Ω → W → H) (v : W → H) (x : Ω) : ℝ :=
  ∫ w, ⟪η x w, v w⟫ ∂M

def pairPilotCoefficient {Ω : Type*} {d : ℕ} (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (x : Ω)
    (w : Covariate d × Covariate d) : PairVector := bar w + η x w

theorem regularPairDesignMeasure_ae_of_supported {d : ℕ}
    (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k)
    {P : Covariate d × Covariate d → Prop}
    (hp : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → P w) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, P w := by
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' (measurableSet_eq_fun
    ((regular_grid_cell_measurable k hk).comp measurable_fst)
    ((regular_grid_cell_measurable k hk).comp measurable_snd))).2
  filter_upwards [hp] with w hw hs
  exact hw (by simp [sameLabelKernel, show regularGridCell k hk w.1 = regularGridCell k hk w.2 from hs])

structure PairPilotAssumptions {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k) (μ : Measure Ω)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ) : Prop where
  constantNonnegative : 0 ≤ Cp
  budgetNonnegative : 0 ≤ W
  barMeasurable : Measurable bar
  noiseMeasurable : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2)
  barBound : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → ‖bar w‖ ≤ Cp
  noiseSection : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → MemLp (fun x => η x w) 2 μ
  noiseEnergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell k hk) w ≠ 0 → (∫ x, ‖η x w‖ ^ 2 ∂μ) ≤ Cp * W
  noiseCentered : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0
  lamNonnegative : 0 ≤ lam
  linearTest : ∀ v : (Covariate d × Covariate d) → PairVector,
    MemLp v 2 (regularPairDesignMeasure θ k hk) →
    (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
      lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk

theorem PairPilotAssumptions.mono_lam {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {θ : RegressionParameter d} {k : ℕ} {hk : 0 < k} {μ : Measure Ω}
    {bar : Covariate d × Covariate d → PairVector}
    {η : Ω → Covariate d × Covariate d → PairVector} {Cp W lam lam' : ℝ}
    (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam) (hl : lam ≤ lam') :
    PairPilotAssumptions θ k hk μ bar η Cp W lam' :=
  { hp with
    lamNonnegative := hp.lamNonnegative.trans hl
    linearTest := fun v hv => (hp.linearTest v hv).trans
      (mul_le_mul_of_nonneg_right hl (integral_nonneg fun w => sq_nonneg ‖v w‖)) }

def twoScalarPilotVector (a b : ℝ) : PairVector :=
  (a - b) • pairCoordinateVector 1 - a • pairCoordinateVector 2

theorem twoScalarPilotVector_coordinates (a b : ℝ) :
    twoScalarPilotVector a b = WithLp.toLp 2 ![0, a - b, -a] := by
  ext i; fin_cases i <;> simp [twoScalarPilotVector, pairCoordinateVector]

theorem pairPilotAssumptions_of_two_scalars
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k)
    (bar : Covariate d × Covariate d → PairVector)
    (a b : Ω → Covariate d × Covariate d → ℝ)
    {Cp W point test Λ : ℝ} (hCp : 0 ≤ Cp) (hW : 0 ≤ W)
    (htest : 0 ≤ test) (hΛ : 0 < Λ) (hpoint : 5 * point ≤ Cp)
    (hmbar : Measurable bar)
    (hma : Measurable (fun z : Ω × (Covariate d × Covariate d) => a z.1 z.2))
    (hmb : Measurable (fun z : Ω × (Covariate d × Covariate d) => b z.1 z.2))
    (hbar : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 → ‖bar w‖ ≤ Cp)
    (hsections : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        MemLp (fun x => a x w) 2 μ ∧ MemLp (fun x => b x w) 2 μ)
    (henergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell k hk) w ≠ 0 →
        (∫ x, a x w ^ 2 ∂μ) ≤ point * W ∧ (∫ x, b x w ^ 2 ∂μ) ≤ point * W)
    (hcenter : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      (∫ x, a x w ∂μ) = 0 ∧ (∫ x, b x w ∂μ) = 0)
    (hinta : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) → ∀ x,
        Integrable (fun w => v w * a x w) (regularPairDesignMeasure θ k hk))
    (hintb : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) → ∀ x,
        Integrable (fun w => v w * b x w) (regularPairDesignMeasure θ k hk))
    (hLa : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        MemLp (fun x => ∫ w, v w * a x w ∂regularPairDesignMeasure θ k hk) 2 μ)
    (hLb : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        MemLp (fun x => ∫ w, v w * b x w ∂regularPairDesignMeasure θ k hk) 2 μ)
    (hEa : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        (∫ x, (∫ w, v w * a x w ∂regularPairDesignMeasure θ k hk) ^ 2 ∂μ) ≤
          (test * W / Λ) * ∫ w, v w ^ 2 ∂regularPairDesignMeasure θ k hk)
    (hEb : ∀ v : (Covariate d × Covariate d) → ℝ,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
        (∫ x, (∫ w, v w * b x w ∂regularPairDesignMeasure θ k hk) ^ 2 ∂μ) ≤
          (test * W / Λ) * ∫ w, v w ^ 2 ∂regularPairDesignMeasure θ k hk) :
    PairPilotAssumptions θ k hk μ bar (fun x w => twoScalarPilotVector (a x w) (b x w))
      Cp W (6 * (test * W / Λ)) := by
  have hnsq (u v : ℝ) : ‖twoScalarPilotVector u v‖ ^ 2 ≤ 3 * u ^ 2 + 2 * v ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, twoScalarPilotVector_coordinates]
    simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      Fin.sum_univ_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, neg_sq]
    nlinarith only [sq_nonneg (u + v)]
  have hmlp {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      MemLp (fun x => twoScalarPilotVector (f x) (g x)) 2 μ := by
    have hs : AEStronglyMeasurable (fun x => twoScalarPilotVector (f x) (g x)) μ :=
      ((hf.aestronglyMeasurable.sub hg.aestronglyMeasurable).smul_const _).sub (hf.aestronglyMeasurable.smul_const _)
    exact (memLp_two_iff_integrable_sq_norm hs).2
      (((hf.integrable_sq.const_mul 3).add (hg.integrable_sq.const_mul 2)).mono' (hs.norm.pow 2)
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hnsq _ _))
  refine ⟨hCp, hW, hmbar, ((hma.sub hmb).smul measurable_const).sub (hma.smul measurable_const), hbar, ?_, ?_, ?_, by positivity, ?_⟩
  · filter_upwards [hsections] with w hw hs; exact hmlp (hw hs).1 (hw hs).2
  · filter_upwards [hsections, henergy] with w hw he hs
    have h := integral_mono (hmlp (hw hs).1 (hw hs).2).norm.integrable_sq
      (((hw hs).1.integrable_sq.const_mul 3).add ((hw hs).2.integrable_sq.const_mul 2)) (fun x => hnsq _ _)
    change (∫ x, ‖twoScalarPilotVector (a x w) (b x w)‖ ^ 2 ∂μ) ≤ (∫ x, 3 * a x w ^ 2 + 2 * b x w ^ 2 ∂μ) at h
    rw [integral_add (f := fun x => 3 * a x w ^ 2) (g := fun x => 2 * b x w ^ 2)
      ((hw hs).1.integrable_sq.const_mul 3) ((hw hs).2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at h
    have hm := mul_le_mul_of_nonneg_right hpoint hW
    nlinarith only [h, (he hs).1, (he hs).2, hm]
  · filter_upwards [regularPairDesignMeasure_ae_of_supported θ k hk hsections, hcenter] with w hw hc
    have hai := hw.1.integrable (by norm_num); have hbi := hw.2.integrable (by norm_num)
    have hs1 : Integrable (fun x => (a x w - b x w) • pairCoordinateVector 1) μ := (hai.sub hbi).smul_const _
    have hs2 : Integrable (fun x => a x w • pairCoordinateVector 2) μ := hai.smul_const _
    unfold twoScalarPilotVector
    rw [integral_sub hs1 hs2, integral_smul_const, integral_smul_const, integral_sub hai hbi, hc.1, hc.2]; simp
  · intro v hv
    let M := regularPairDesignMeasure θ k hk
    have hcoord (i : Fin 3) : MemLp (fun w => v w i) 2 M :=
      hv.mono ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable hv.aestronglyMeasurable)
        (Eventually.of_forall fun w => PiLp.norm_apply_le (v w) i)
    let vA (w : Covariate d × Covariate d) := v w 1 - v w 2; let vB (w : Covariate d × Covariate d) := v w 1
    have hvA : MemLp vA 2 M := (hcoord 1).sub (hcoord 2); have hvB : MemLp vB 2 M := hcoord 1
    let A (x : Ω) := ∫ w, vA w * a x w ∂M; let B (x : Ω) := ∫ w, vB w * b x w ∂M
    have heq (x : Ω) : PilotFields.test (M := M) (fun x w => twoScalarPilotVector (a x w) (b x w)) v x = A x - B x := by
      unfold PilotFields.test
      have hi (w : Covariate d × Covariate d) : ⟪twoScalarPilotVector (a x w) (b x w), v w⟫ = vA w * a x w - vB w * b x w := by
        rw [twoScalarPilotVector_coordinates]; simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ, vA, vB]; ring
      simp_rw [hi]; exact integral_sub (hinta vA hvA x) (hintb vB hvB x)
    have hA := hLa vA hvA; have hB := hLb vB hvB
    have hsq := integral_mono (hA.sub hB).integrable_sq ((hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul 2))
      (fun x => show (A x - B x) ^ 2 ≤ 2 * A x ^ 2 + 2 * B x ^ 2 by nlinarith only [sq_nonneg (A x + B x)])
    change (∫ x, (A x - B x) ^ 2 ∂μ) ≤ (∫ x, 2 * A x ^ 2 + 2 * B x ^ 2 ∂μ) at hsq
    rw [integral_add (f := fun x => 2 * A x ^ 2) (g := fun x => 2 * B x ^ 2)
      (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at hsq
    have hwt : (∫ w, vA w ^ 2 ∂M) + (∫ w, vB w ^ 2 ∂M) ≤ 3 * ∫ w, ‖v w‖ ^ 2 ∂M := by
      rw [← integral_add hvA.integrable_sq hvB.integrable_sq, ← integral_const_mul]
      refine integral_mono (hvA.integrable_sq.add hvB.integrable_sq) (hv.norm.integrable_sq.const_mul 3) fun w => ?_
      have hn : ‖v w‖ ^ 2 = v w 0 ^ 2 + v w 1 ^ 2 + v w 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_succ, add_assoc]
      dsimp [vA, vB]; nlinarith only [hn, sq_nonneg (v w 1 + v w 2), sq_nonneg (v w 0), sq_nonneg (v w 2)]
    simp_rw [heq]
    have hm := mul_le_mul_of_nonneg_left hwt (div_nonneg (mul_nonneg htest hW) hΛ.le)
    have hca := hEa vA hvA; have hcb := hEb vB hvB
    dsimp only [A, B] at hsq
    nlinarith only [hsq, hca, hcb, hm]

theorem scalarPilot_covariance_sample_budget {Cp W test Λ n : ℝ}
    (hn : 0 < n) (hW : 0 ≤ W) (htest : 0 ≤ test) (hΛ : n / 12 ≤ Λ)
    (hCp : 72 * test ≤ Cp ^ 2) : 6 * (test * W / Λ) ≤ Cp ^ 2 * W / n := by
  have hΛ0 : 0 < Λ := (div_pos hn (by norm_num)).trans_le hΛ
  rw [← mul_div_assoc, div_le_div_iff₀ hΛ0 hn]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp hW) hn.le
  have h2 := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (sq_nonneg Cp) hW)
  nlinarith only [h1, h2]

end NearlyMinimax
