module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.ConvexTest
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsRegularity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # The exceptional set has volume of order r^(4d) -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

open MeasureTheory Set Parabolic Evolution Filter
open scoped Topology MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ}

abbrev center (d : ℕ) : KineticPoint d := ⟨1,0,0⟩

def tube (d : ℕ) (r : ℝ) := KineticPoint.equivProd d ⁻¹'
  (Ioo 0 1 ×ˢ {q : XV d | rho q ≤ r})

theorem measurableSet_tube d r : MeasurableSet (tube d r) :=
  (measurableSet_Ioo.prod (isCompact_rho_sublevel d r).measurableSet).preimage
    (KineticPoint.measurable_equivProd d)

theorem tube_volume d {r} (hr : 0 < r) :
    volume (tube d r) = ENNReal.ofReal (r ^ (4 * d)) * volume {q : XV d | rho q ≤ 1} := by
  rw [tube, (KineticPoint.measurePreserving_equivProd d).measure_preimage
    (measurableSet_Ioo.prod (isCompact_rho_sublevel d r).measurableSet).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, one_mul]
  have he : {q : XV d | rho q ≤ r} = dilate r⁻¹ ⁻¹' {q | rho q ≤ 1} := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage, rho_dilate _ (inv_pos.mpr hr), inv_mul_eq_div,
      div_le_iff₀ hr, one_mul]
  rw [he, ← Measure.map_apply (show Measurable (dilate (d:=d) r⁻¹) from (dilationLinearMap d r⁻¹).continuous.measurable)
    (isCompact_rho_sublevel d 1).measurableSet, map_dilate_volume _ _ (inv_pos.mpr hr),
    Measure.smul_apply, smul_eq_mul, inv_inv]

theorem test_smooth {F : XV d → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => test F ((KineticPoint.equivProd d).symm q)) :=
  smooth_theta.comp (contDiff_fst.sub (hs.comp contDiff_snd))

theorem test_measurable {F : XV d → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) F)
    (A : XV d → PDE.Mat d) (hA : ∀ i k, Measurable (fun q => A q i k)) :
    Measurable (backwardOperator (fun _ x v => A (x, v)) (test F)) := by
  have hr : IsKineticC112On (test F) univ :=
    TheoremA.isKineticC112On_of_contDiffOn isOpen_univ
      ((test_smooth hs).comp (evolutionProdCLE d).contDiff).contDiffOn
  have ht := (continuousOn_univ.mp hr.continuousOn_kineticTimeDerivative).measurable
  have hx := (continuousOn_univ.mp hr.continuousOn_kineticPositionGradient).measurable
  have hv := continuousOn_univ.mp hr.continuousOn_kineticVelocityHessian
  apply Measurable.sub (ht.add (Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply i).comp continuous_velocity.measurable).mul
      ((measurable_pi_apply i).comp hx))))
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun k _ =>
    ((hA i k).comp (continuous_position.prodMk continuous_velocity).measurable).mul
      (((continuous_apply k).comp ((continuous_apply i).comp hv)).measurable)))

namespace Profile
variable {α : ℝ} (P : Profile d α)

theorem vanishes {r} (ha : 0 < α) (hr : 0 < r) (h1 : r ≤ 1) (z)
    (hz : z ∈ initialFullLateralBoundary (center d) 1) : test (P.value r) z = 0 := by
  apply theta_zero
  suffices z.time ≤ P.value r (z.position,z.velocity) from sub_nonpos.mpr this
  have ht : z.time ≤ 1 := closure_minimal (s := backwardCylinder (center d) 1)
    (t := {p | p.time ≤ 1}) (fun _ h => h.2.1.le) (isClosed_le continuous_time continuous_const) hz.1
  have hb := rho_coordinate_bounds (z.position,z.velocity)
  have he (x : PDE.Vec d) (hx : x ∈ PDE.euclideanSphere 0 1) : PDE.vecEuclideanNorm x = 1 := by
    have h : PDE.vecNormSq x = 1 := by
      simpa [PDE.euclideanSphere, PDE.euclideanSqDist] using hx
    simp [PDE.vecEuclideanNorm, h]
  rcases hz.2 with (h|h)|h
  · have h0 : z.time = 0 := by simpa [center] using h
    exact h0.le.trans (P.value_nonneg _ _ hr)
  · exact ht.trans (P.value_ge hr ha h1 ((he _ h).ge.trans hb.2))
  · have e := he z.position (by simpa [relativePosition, center] using h)
    exact ht.trans (P.value_ge hr ha h1 (le_of_pow_le_pow_left₀ 
      (by norm_num : 3 ≠ 0) (rho_nonneg _) (by simpa using e.ge.trans hb.1)))

theorem elliptic {r} {B} (hb : B = P.field ∨ B = P.fieldAt r) q :
    P.l • 1 ≤ B q ∧ B q ≤ P.L • 1 := by
  obtain ⟨z,hz,e⟩ := P.range hb q
  exact e ▸ P.ell z hz

theorem decay p (ha : 0 < α) (ha1 : α < 1) (hp : 0 < p)
    (hrate : 0 < α - 2 + 4 * d / p) (r : ℕ → ℝ)
    (hr : ∀ j, 0 < r j) (h1 : ∀ j, r j ≤ 1) (hr0 : Tendsto r atTop (𝓝 0))
    (B : ℕ → XV d → PDE.Mat d) (hb : ∀ j, B j = P.field ∨ B j = P.fieldAt (r j)) :
    Tendsto (fun j => eLpNorm
      (fun z => max (backwardOperator (fun _ x v => B j (x,v)) (test (P.value (r j))) z) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder (center d) 1))) atTop (𝓝 0) := by
  obtain ⟨C, hc, hC⟩ := P.core
  let V := volume {q : XV d | rho q ≤ 1}
  have hV : V ≠ ⊤ := (isCompact_rho_sublevel d 1).measure_lt_top.ne
  let D := (1 + C) * V.toReal ^ (1 / p)
  have ht : Tendsto (fun j => ENNReal.ofReal (D * r j ^ (α - 2 + 4 * d / p))) atTop (𝓝 0) := by
    have h := (hr0.rpow_const (Or.inr hrate.le)).const_mul D
    simpa [Function.comp_def, Real.zero_rpow hrate.ne'] using (ENNReal.continuous_ofReal.tendsto _).comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro j
  have hm : ∀ i k, Measurable (fun q => B j q i k) := by
    rcases hb j with h|h <;> rw [h]
    · exact P.field_measurable
    · exact fun i k => (P.fieldAt_smooth _ i k).continuous.measurable
  have hf := ((test_measurable (P.value_smooth (r j)) _ hm).max (measurable_const (a := (0:ℝ)))).aestronglyMeasurable
    (μ := volume.restrict (backwardCylinder (center d) 1))
  let b := (1 + C) * r j ^ (α - 2)
  have hpj := hr j
  have hbj : 0 ≤ b := by unfold b; positivity
  refine (eLpNorm_mono_ae (g := (tube d (r j)).indicator (fun _ => b)) hf ?_).trans ?_
  · filter_upwards [ae_restrict_mem (isOpen_backwardCylinder _ _ zero_lt_one).measurableSet] with z hz
    let q := (z.position,z.velocity)
    have hB : 0 ≤ B j q := (smul_nonneg P.pos.le zero_le_one).trans (P.elliptic (hb j) q).1
    have hle := test_le (P.value_smooth (r j)) (B j) z.time q hB
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le (hle.trans ?_) (norm_nonneg _)
    by_cases hv : P.value (r j) q < 1
    · have hl : 0 ≤ slope (z.time - P.value (r j) q) := Real.smoothTransition.nonneg _
      by_cases hq : rho q ≤ r j
      · have hs : z ∈ tube d (r j) := ⟨⟨by simpa [center] using! hz.1, hz.2.1⟩, hq⟩
        rw [indicator_of_mem hs, Real.norm_of_nonneg hbj]
        have hpow : 1 ≤ r j ^ (α - 2) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpj (h1 j) (by linarith)
        apply (mul_le_mul_of_nonneg_left (show 1 - stat (P.value (r j)) q (B j q) ≤ b from by
          unfold b; linarith [hC _ hpj _ (hb j) q hq]) hl).trans
        exact mul_le_of_le_one_left hbj (Real.smoothTransition.le_one _)
      exact (mul_nonpos_of_nonneg_of_nonpos hl
        (sub_nonpos.mpr (P.outer hpj ha ha1 (h1 j) (hb j) (not_le.mp hq) hv))).trans (norm_nonneg _)
    · have htime : z.time < 1 := hz.2.1
      rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact norm_nonneg _
  · refine (eLpNorm_restrict_le _ _ _ _).trans_eq ?_
    rw [eLpNorm_indicator_const (measurableSet_tube _ _).nullMeasurableSet
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      ← ofReal_norm, Real.norm_of_nonneg hbj, tube_volume d hpj]
    change ENNReal.ofReal b * (ENNReal.ofReal (r j ^ (4*d)) * V) ^ (1 / p) = _
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul hbj,
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast_mul hpj.le]
    dsimp only
    rw [show ((4 * d : ℕ) : ℝ) * (1 / p) = 4 * d / p by push_cast; ring, Real.rpow_add hpj]
    unfold D b
    congr 1; ring

end Profile
end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
