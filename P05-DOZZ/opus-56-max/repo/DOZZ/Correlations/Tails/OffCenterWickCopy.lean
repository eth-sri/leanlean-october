module

public import DOZZ.Correlations.Tails.RandomScalarLimit
import DOZZ.Correlations.Tails.GaussianPinCopy
import DOZZ.Correlations.Tails.OffCenterCircleLaw
import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The copied local circle field used in the one-insertion tail estimate. -/
def copiedCircle {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ)
    (z : ℂ) (q : Ω × Ω) (p : localCircle) : ℝ :=
  Xc q.2 z 0 + (Xc q.1 (z + p.val.1) p.val.2 - Xc q.1 z 0) +
    localPinCoefficient z p.val.1 * (Xc q.2 z 0 - Xc q.1 z 0)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
  (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {z : ℂ} (hz : 2 ≤ ‖z‖)

include hX hc hz

/-- The original translated circle law retains the pin-dependent variance. -/
theorem offCenter_circle_hasLaw (p : localCircle) :
    HasLaw (fun ω => Xc ω (z + p.val.1) p.val.2)
      (gaussianReal 0 (p.val.2 + 2 * Real.log ‖z + p.val.1‖).toNNReal) P := by
  obtain ⟨hG, hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hg := hG.hasGaussianLaw_eval (z + p.val.1, p.val.2)
  refine ⟨hg.aemeasurable, ?_⟩
  simp_all [hg.map_eq_gaussianReal, ← covariance_self hg.aemeasurable, offCenter_circle_self_covariance hz hX hc p]

/-- The field replacement preserves every finite local circle vector. -/
theorem copied_circle_fdd_law {ι : Type*} (hm : Measurable  fun q : Ω ×  ℂ × ℝ  => Xc q.1 q.2.1 q.2.2 ) {p : ι → localCircle} :
    P.map (fun ω i => Xc ω (z + (p i).val.1) (p i).val.2) =
      (P.prod P).map  fun q i => copiedCircle Xc z q (p i)  := by
  let E (f : Option localCircle → ℝ) (i : ι) := f (some (p i))
  have hE : Measurable E := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have h := congrArg (fun μ => μ.map E)
    (show P.map (fun ω j => j.elim (Xc ω z 0) fun p => Xc ω (z + p.val.1) p.val.2) = (P.prod P).map (fun q j => j.elim (Xc q.2 z 0) fun p => Xc q.2 z 0 + (Xc q.1 (z + p.val.1) p.val.2 - Xc q.1 z 0) + localPinCoefficient z p.val.1 * (Xc q.2 z 0 - Xc q.1 z 0)) by
      let k (j : Option localCircle) := j.elim (z, 0) fun p => (z + p.val.1, p.val.2)
      let Z : Option localCircle → Ω → ℝ := fun j ω => Xc ω (k j).1 (k j).2
      rw [← show (fun ω j => Z j ω) =
           fun ω j => j.elim (Xc ω z 0)
            fun p => Xc ω (z + p.val.1) p.val.2  by
          funext ω j
          cases j <;> rfl, gaussian_pin_copy_law (P := P) (Z := Z) ((circleAverage_isGaussianProcess P X Xc hX hc).1.comp_right k) (by fun_prop) (offCenter_pin_variance_pos z hz).ne' (offCenter_origin_variance X Xc hX hc z hz)]
      congr 1
      funext q j
      cases j with
      | none => rfl
      | some p =>
        change Xc q.1 (z + p.val.1) p.val.2 +
          covariance (fun ω => Xc ω (z + p.val.1) p.val.2) (fun ω => Xc ω z 0) P /
            _ * (Xc q.2 z 0 - Xc q.1 z 0) = _
        rw [show covariance _ _ P = Real.log ‖z + p.val.1‖ + Real.log ‖z‖ by
            have hp := circle_pin_exterior _ p.val.2
              (localCircle_exterior (z := z) hz p)
            have hzpin := circle_pin_exterior z 0
              (by grind [Real.exp_zero])
            have hp0 : circleLogPotential ‖p.val.1‖₊
                ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 := by
              simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖p.val.1‖₊)
                ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ p.property
            rw [(fun x y r => circleAverage_covariance (P := P) (X := X) (Xc := Xc) x y hX r hc)]
            simp_all]
        simp
        unfold localPinCoefficient
        field_simp [(Real.log_pos (by linarith)).ne']
        ring)
  rw [Measure.map_map hE (by
      apply measurable_pi_iff.mpr
      intro j
      cases j with
      | none => measurability
      | some p => measurability), Measure.map_map hE (by
      apply measurable_pi_iff.mpr
      intro j
      have h2 x r : Measurable (fun q : Ω × Ω => Xc q.2 x r) :=
        hm.comp (measurable_snd.prodMk (measurable_const (a := (x, r))))
      cases j with
      | none => exact h2 ..
      | some p =>
        exact ((h2 ..).add (by fun_prop)).add
          (by fun_prop))] at h
  assumption

end DOZZ.Proofs
