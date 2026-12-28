module

public import DOZZ.FourPoint.BPZ.WardDefs
public import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.BPZ.SoftUniform

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

private noncomputable local instance bpzMLAAddMonoidBilin :
    AddMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private noncomputable local instance bpzMLAAddCommMonoidBilin :
    AddCommMonoid (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private noncomputable local instance bpzMLAAddCommGroupBilin :
    AddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private noncomputable local instance bpzMLAModuleBilin :
    Module ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

private noncomputable local instance bpzMLANormedAddCommGroupDual :
    NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance

private noncomputable local instance bpzMLANormedSpaceDual :
    NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance

/-- Almost every point differs from a root that is not an atom. -/
theorem bpz_ae_ne_of_atom {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0) : ∀ᵐ x ∂m, x ≠ z := by
  rw [ae_iff]; simpa using hz

/-- The near weight `1_{|x − z₀| < r} w`. -/
theorem bpz_measurable_nearPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable  fun x  => if ‖x - z₀‖ < r then w x else 0  :=
  Measurable.ite (by measurability) hw
    measurable_const

/-- The far weight `1_{|x − z₀| ≥ r} w`. -/
theorem bpz_measurable_farPart {w : ℂ → ℝ} (hw : Measurable w) (z₀ : ℂ) (r : ℝ) :
    Measurable  fun x  => if r ≤ ‖x - z₀‖ then w x else 0  :=
  Measurable.ite (by measurability) hw
    measurable_const

theorem bpz_nearPart_nonneg {w : ℂ → ℝ} (hw0 : ∀ x, 0 ≤ w x) (z₀ : ℂ) (r : ℝ) (x : ℂ) :
    0 ≤  if ‖x - z₀‖ < r then w x else 0  := by
  grind

/-- The first derivative mass is the sum of its near and far parts. -/
theorem bpzSoftMassDeriv_eq_near_add_far {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) (hzm : m {z} = 0)
    (hintz : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m)
    (hn : Integrable (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) m) :
    bpzSoftMassDeriv a ε w m z =
      bpzSoftMassDeriv a ε (fun x => if ‖x - z₀‖ < r then w x else 0) m z +
        bpzSoftMassDeriv a ε (fun x => if r ≤ ‖x - z₀‖ then w x else 0) m z := by
  unfold bpzSoftMassDeriv
  rw [← integral_add (by
      have hv0 :=  bpz_nearPart_nonneg hw0 z₀ r 
      refine Integrable.mono' (hn.const_mul (2 * a))
        (bpz_stronglyMeasurable_softDeriv a ε z (bpz_measurable_nearPart hw ..)).aestronglyMeasurable ?_
      filter_upwards [bpz_ae_ne_of_atom hzm] with x hx
      rw [norm_smul, Real.norm_of_nonneg (hv0 x)]
      exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (hv0 x)).trans_eq (by ring)) (by
      refine Integrable.mono' (hintz.const_mul (4 * a / r))
        (bpz_stronglyMeasurable_softDeriv a ε z (bpz_measurable_farPart hw ..)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      refine bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℝ) hw0 (by positivity)
        (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a) fun hx => ?_
      have h := norm_bpzSoftDeriv_le_far (ε := ε) ha (half_pos hr) (bpzSoft_half_le_norm_sub hz hx)
      have e : 2 * a / (r / 2) = 4 * a / r := by ring
      grind)]
  congr 1
  funext x
  rw [← add_smul]
  grind

/-- The first moment field differs from its far part by the near part. -/
theorem bpz_mom1_sub_le {s J u : ℝ} (hs : 0 ≤ s) (hJ : 0 < J) {L Ln Lf : ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hu : ‖Ln‖ ≤ u) :
    ‖(-s * J ^ (-s - 1)) • L - (-s * J ^ (-s - 1)) • Lf‖ ≤ s * (J ^ (-s - 1) * u) := by
  rw [hL, smul_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hs, abs_of_nonneg (Real.rpow_nonneg hJ.le _)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

/-- The second moment field differs from its far part by terms controlled by the near part. -/
theorem bpz_mom2_sub_le {s J u t v A : ℝ} (hs : 0 ≤ s) (hJ : 0 < J)
    {L Ln Lf : ℂ →L[ℝ] ℝ} {B Bn Bf : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hL : L = Ln + Lf) (hB : B = Bn + Bf) (hu : ‖Ln‖ ≤ u) (hLf : ‖Lf‖ ≤ A * J)
    (hut : u ^ 2 ≤ J * t) (hv : ‖Bn‖ ≤ v) :
    ‖ (s * (s + 1) * J ^ (-s - 2)) • L.smulRight L + (-s * J ^ (-s - 1)) • B  -
      ((s * (s + 1) * J ^ (-s - 2)) • Lf.smulRight Lf + (-s * J ^ (-s - 1)) • Bf)‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) +
        s * (J ^ (-s - 1) * v) := by
  have hu0  := (norm_nonneg _).trans hu
  have hJ2 : 0 ≤ J ^ (-s - 2) := Real.rpow_nonneg hJ.le _
  have hJ1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have hc2 : 0 ≤ s * (s + 1) * J ^ (-s - 2) := by
    positivity
  have hJJ : J ^ (-s - 2) * J = J ^ (-s - 1) := by
    rw [show -s - 2 =  -s - 1  - 1 by ring]
    exact bpzRpow_pred_mul hJ _
  have e :  (s * (s + 1) * J ^ (-s - 2)) • L.smulRight L + (-s * J ^ (-s - 1)) • B  -
      ((s * (s + 1) * J ^ (-s - 2)) • Lf.smulRight Lf + (-s * J ^ (-s - 1)) • Bf) =
      (s * (s + 1) * J ^ (-s - 2)) • (L.smulRight L - Lf.smulRight Lf) +
        (-s * J ^ (-s - 1)) • Bn := by
    grind [smul_sub, smul_add]
  have hLL : ‖L.smulRight L - Lf.smulRight Lf‖ ≤ u * (u + 2 * (A * J)) := by
    refine (show ‖L.smulRight L - Lf.smulRight Lf‖ ≤ ‖L - Lf‖ * (‖L‖ + ‖Lf‖) by
        rw [show L.smulRight L - Lf.smulRight Lf = (L - Lf).smulRight L + Lf.smulRight (L - Lf) by
            ext h k
            simp
            ring]
        calc _ ≤ ‖L - Lf‖ * ‖L‖ + ‖Lf‖ * ‖L - Lf‖ := (norm_add_le ..).trans_eq (by simp)
          _ = ‖L - Lf‖ * (‖L‖ + ‖Lf‖) := by ring).trans ?_
    have hLn : ‖L‖ ≤ u + A * J := by
      rw [hL]; exact (norm_add_le _ _).trans (add_le_add hu hLf)
    rw [show L - Lf = Ln by grind]
    exact (mul_le_mul hu (add_le_add hLn hLf) (by positivity) hu0).trans_eq (by ring)
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc2, Real.norm_eq_abs _, abs_mul,
    abs_neg, abs_of_nonneg hs, abs_of_nonneg hJ1]
  have h1 : s * (s + 1) * J ^ (-s - 2) * ‖L.smulRight L - Lf.smulRight Lf‖ ≤
      s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) := by
    calc s * (s + 1) * J ^ (-s - 2) * ‖L.smulRight L - Lf.smulRight Lf‖ ≤ s * (s + 1) * J ^ (-s - 2) * u ^ 2 +
          2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := (mul_le_mul_of_nonneg_left hLL hc2).trans_eq (by ring)
      _ ≤ s * (s + 1) * J ^ (-s - 2) * (J * t) +
          2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := by
          gcongr
      _ = s * (s + 1) * (J ^ (-s - 2) * J * t) +
          2 * s * (s + 1) * A * (J ^ (-s - 2) * J * u) := by ring
      _ = s * (s + 1) * (J ^ (-s - 1) * t) + 2 * s * (s + 1) * A * (J ^ (-s - 1) * u) := by
          grind
  have h2 : s * _ * ‖Bn‖ ≤ s * (J ^ (-s - 1) * v) := (mul_le_mul_of_nonneg_left hv (mul_nonneg hs hJ1)).trans_eq (by ring)
  linarith

end DOZZ.Proofs

end
