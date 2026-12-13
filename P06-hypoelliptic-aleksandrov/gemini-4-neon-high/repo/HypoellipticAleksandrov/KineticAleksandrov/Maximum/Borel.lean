module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ReflectionCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open Set

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
/-- The source permits either the full positive part or its positive-solution localisation. -/
abbrev borelSource {d : ℕ} (localised : Bool) (u f : KineticPoint d → ℝ) :
    KineticPoint d → ℝ :=
  if localised then {P | 0 < u P}.indicator (fun P => max (f P) 0)
  else fun P => max (f P) 0

/-- The source smooth estimate, with its constant fixed before coefficient and cylinder. -/
abbrev BorelSmoothEstimate {d : ℕ} (lam Lam p alpha C₀ : ℝ) (localised : Bool) : Prop :=
  ∀ A : CoefficientField d,
    IsSmoothCoefficient A → IsSymmetricCoefficient A →
    HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
    ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
    ∀ u f : KineticPoint d → ℝ,
    ContinuousOn u (closure (backwardCylinder P₀ R)) →
    IsKineticC112On u (backwardCylinder P₀ R) →
    Measurable f → MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
    (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
      C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
        (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal

section
variable {d : ℕ} (localised : Bool) (u f : KineticPoint d → ℝ)

/-- Both source variants are nonnegative pointwise. -/
theorem borelSource_nonneg
    (P : KineticPoint d) : 0 ≤ borelSource localised u f P := by
  cases localised
  · exact le_max_right _ _
  · by_cases h : 0 < u P
    · simpa only [borelSource,ite_true,indicator_of_mem (show P ∈ {z | 0 < u z} from h)] using
        (le_max_right (f P) 0)
    · simp only [borelSource,ite_true,indicator_of_notMem (show P ∉ {z | 0 < u z} from h),le_refl]

/-- A nonnegative additive error changes either source variant by at most that error. -/
theorem borelSource_error_le
    {e : KineticPoint d → ℝ} (P : KineticPoint d) (he : 0 ≤ e P) :
    |borelSource localised u (f + e) P - borelSource localised u f P| ≤ e P := by
  have hscalar : |max (f P + e P) 0 - max (f P) 0| ≤ e P := by
    by_cases hf : 0 ≤ f P
    · rw [max_eq_left hf,max_eq_left (add_nonneg hf he)]
      simp only [add_sub_cancel_left,abs_of_nonneg he,le_refl]
    · rw [max_eq_right (le_of_not_ge hf),sub_zero]
      by_cases hfe : 0 ≤ f P + e P
      · rw [max_eq_left hfe,abs_of_nonneg hfe]
        linarith only [hf]
      · simpa only [max_eq_right (le_of_not_ge hfe),abs_zero] using he
  cases localised
  · exact hscalar
  · by_cases h : 0 < u P
    · simpa only [borelSource,ite_true,indicator_of_mem (show P ∈ {z | 0 < u z} from h),
        Pi.add_apply] using
        hscalar
    · simp only [borelSource,ite_true,indicator_of_notMem (show P ∉ {z | 0 < u z} from h),
        sub_self,abs_zero,he]
end

end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
open scoped ENNReal
section
variable {d : ℕ}

/-- Backward cylinders are open in the existing physical coordinate topology. -/
theorem isOpen_backwardCylinder (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    IsOpen (backwardCylinder P₀ R) := by
  have ho := isOpen_forwardCylinder (kineticReflection P₀) R hR
  rw [← kineticReflection_image_backwardCylinder P₀ R hR] at ho
  exact (kineticReflectionHomeomorph d).isOpen_image.mp ho

/-- Local continuity of the solution suffices for its positive-set source localisation. -/
theorem borelSource_memLp {D : Set (KineticPoint d)} (hD : IsOpen D)
    (localised : Bool) (u f : KineticPoint d → ℝ) (hu : ContinuousOn u D)
    {p : ℝ≥0∞} (hf : MemLp (fun P => max (f P) 0) p (volume.restrict D)) :
    MemLp (borelSource localised u f) p (volume.restrict D) := by
  cases localised
  · exact hf
  · have hS : MeasurableSet (D ∩ {P | 0 < u P}) :=
      (hu.isOpen_inter_preimage hD isOpen_Ioi).measurableSet
    have heq : (D ∩ {P | 0 < u P}).indicator (fun P => max (f P) 0) =ᵐ[volume.restrict D]
        borelSource true u f := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with P hP
      simp only [indicator,mem_inter_iff,mem_ofPred_eq,hP,true_and,borelSource,
        ite_true]
    exact (hf.indicator hS).ae_eq heq

/-- The operator change is precisely minus the coefficient Hessian contraction. -/
theorem borel_backwardOperator_sub (C A : CoefficientField d)
    (u : KineticPoint d → ℝ) (P : KineticPoint d) :
    backwardOperatorOfTimeVelocityCoefficient C u P -
      backwardOperatorOfTimeVelocityCoefficient A u P =
      -matrixContraction (C P.time P.velocity - A P.time P.velocity)
        (kineticVelocityHessian u P) := by
  rw [backwardOperatorOfTimeVelocityCoefficient_apply,
    backwardOperatorOfTimeVelocityCoefficient_apply]
  unfold matrixContraction
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring
end

end

section
open Filter
open scoped Topology
section
variable (R : ℝ)

/-- A valid inner error scale for every natural index, starting at zero. -/
def borelInnerDelta (n : ℕ) : ℝ := R ^ 2 / (4 * ((n : ℝ) + 1))

/-- Every scale is positive and below half the original time depth. -/
theorem borelInnerDelta_valid (hR : 0 < R) (n : ℕ) :
    0 < borelInnerDelta R n ∧ borelInnerDelta R n < R ^ 2 / 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 4 * ((n : ℝ) + 1) := by positivity
  have hR2 := sq_pos_of_pos hR
  refine ⟨div_pos hR2 hd,?_⟩
  rw [borelInnerDelta,div_lt_iff₀ hd]
  nlinarith

/-- The scale tends to zero with the centre and original radius fixed. -/
theorem borelInnerDelta_tendsto :
    Tendsto (borelInnerDelta R) atTop (𝓝 0) := by
  have heq : borelInnerDelta R = fun (n : ℕ) => R ^ 2 / 4 * (1 / ((n : ℝ) + 1)) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [borelInnerDelta]
    field_simp
  rw [heq]
  convert! tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R ^ 2 / 4) using 1
  simp only [mul_zero]

/-- Radius of the concrete reflected inner cylinder. -/
def borelInnerRadius (hR : 0 < R) (n : ℕ) : ℝ :=
  innerRatio R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2 * R

/-- Positivity holds at every index, without discarding the first cylinder. -/
theorem borelInnerRadius_pos (hR : 0 < R) (n : ℕ) :
    0 < borelInnerRadius R hR n :=
  mul_pos (innerRatio_spec R hR _ (borelInnerDelta_valid R hR n).1
    (borelInnerDelta_valid R hR n).2).1 hR

/-- The inner radii tend to the original radius, including arbitrary real powers later. -/
theorem borelInnerRadius_tendsto (hR : 0 < R) :
    Tendsto (borelInnerRadius R hR) atTop (𝓝 R) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (((borelInnerDelta_tendsto R).const_mul 2).div_const (R ^ 2)))
  have ht' : Tendsto (fun n => (1 : ℝ) - 2 * borelInnerDelta R n / R ^ 2)
      atTop (𝓝 1) := by simpa only [mul_zero,zero_div,sub_zero] using ht
  have hs := (continuous_sqrt.tendsto 1).comp ht'
  change Tendsto (fun n => sqrt (1 - 2 * borelInnerDelta R n / R ^ 2) * R)
    atTop (𝓝 R)
  simpa only [Function.comp_def,sqrt_one,one_mul] using hs.mul_const R

end

section
variable {d : ℕ} (P₀ : KineticPoint d) (R : ℝ)

/-- The source shifted backward centre for the concrete sequence. -/
def borelInnerCentre (n : ℕ) : KineticPoint d :=
  ⟨P₀.time - borelInnerDelta R n,
    P₀.position - borelInnerDelta R n • P₀.velocity,P₀.velocity⟩

/-- Every backward interior point eventually lies in the shifted inner cylinders. -/
theorem borel_inner_exhaustion (hR : 0 < R)
    (P : KineticPoint d) (hP : P ∈ backwardCylinder P₀ R) :
    ∀ᶠ n in atTop, P ∈ backwardCylinder (borelInnerCentre P₀ R n) (borelInnerRadius R hR n) := by
  have hP' : kineticReflection P ∈ forwardCylinder (kineticReflection P₀) R hR := by
    rw [← kineticReflection_image_backwardCylinder P₀ R hR]
    exact mem_image_of_mem _ hP
  obtain ⟨η,hη,hmem⟩ := innerCylinder_exhaustion (kineticReflection P₀) R hR
    (kineticReflection P) hP'
  have hsmall := (tendsto_order.mp (borelInnerDelta_tendsto R)).2 η hη
  filter_upwards [hsmall] with n hn
  have hm := hmem (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2 hn
  change P ∈ backwardCylinder
    ⟨P₀.time - borelInnerDelta R n,P₀.position - borelInnerDelta R n • P₀.velocity,
      P₀.velocity⟩ (borelInnerRadius R hR n)
  unfold borelInnerRadius
  rw [← kineticReflection_image_innerCylinder P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2]
  exact ⟨kineticReflection P,hm,kineticReflection_involutive P⟩
end

end

section
open MeasureTheory Filter
open scoped Topology
/-- Every backward kinetic boundary is nonempty, including all grazing conventions. -/
theorem borel_kineticBoundary_nonempty {d : ℕ} (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R) :
    (kineticBoundary P₀ R).Nonempty := by
  have hn := (comparison_exitBoundary_nonempty (kineticReflection P₀) R hR).image
    kineticReflection
  rw [kineticReflection_image_exitBoundary,kineticReflection_involutive P₀] at hn
  exact hn

/-- Inner estimates exhaust the original closure with the same constant and either source norm. -/
theorem borel_boundary_limit {d : ℕ} (p : ℝ) (hp : 1 ≤ p) (alpha C₀ : ℝ)
    (localised : Bool) (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (u f : KineticPoint d → ℝ)
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R)))
    (hinner : ∀ n, ∀ P ∈ closure (backwardCylinder
        (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary
        (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)) +
      C₀ * (borelInnerRadius R hR n) ^ alpha *
        (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
          (volume.restrict (backwardCylinder
            (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)))).toReal) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  let Q := backwardCylinder P₀ R
  let Qn := fun n => backwardCylinder (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
  let F := borelSource localised u f
  let M := sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R)
  let N := (eLpNorm F (ENNReal.ofReal p) (volume.restrict Q)).toReal
  have hQ := isOpen_backwardCylinder P₀ R hR
  have hQn n : IsOpen (Qn n) := isOpen_backwardCylinder _ _ (borelInnerRadius_pos R hR n)
  have hKn n : closure (Qn n) ⊆ Q := by
    have h := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
      (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
    rw [kineticReflection_image_innerCylinder] at h
    exact h
  have hQnQ n : Qn n ⊆ Q := subset_closure.trans (hKn n)
  have hFp : MemLp F (ENNReal.ofReal p) (volume.restrict Q) :=
    borelSource_memLp hQ localised u f (hcont.mono subset_closure) hLp
  have hcover : ∀ᵐ P ∂(volume.restrict Q), ∀ᶠ n in atTop, P ∈ Qn n := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with P hP
    exact borel_inner_exhaustion P₀ R hR P hP
  have htF := borel_indicator_norm_tendsto (lt_of_lt_of_le zero_lt_one hp) F hFp
    (Eventually.of_forall (borelSource_nonneg localised u f)) Qn
    (fun n => (hQn n).measurableSet) hcover
  have heq n : eLpNorm ((Qn n).indicator F) (ENNReal.ofReal p) (volume.restrict Q) =
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (Qn n)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hQn n).measurableSet,
      Measure.restrict_restrict (hQn n).measurableSet,inter_eq_left.mpr (hQnQ n)]
  have htN : Tendsto (fun n => (eLpNorm F (ENNReal.ofReal p)
      (volume.restrict (Qn n))).toReal) atTop (𝓝 N) := by
    simpa only [heq] using htF
  have htR := (continuousAt_rpow_const R alpha (Or.inl hR.ne')).tendsto.comp
    (borelInnerRadius_tendsto R hR)
  have htCoeff := ((tendsto_const_nhds (x := C₀)).mul htR).mul htN
  have hinterior : ∀ P ∈ Q, u P ≤ M + C₀ * R ^ alpha * N := by
    intro P hP
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨η,hη,hboundary⟩ := comparison_kinetic_boundary_approx P₀ R hR u hcont hε
    have hsmall := (tendsto_order.mp (borelInnerDelta_tendsto R)).2 η hη
    have hm := borel_inner_exhaustion P₀ R hR P hP
    have hb : ∀ᶠ n in atTop, u P ≤ M + ε + C₀ * (borelInnerRadius R hR n) ^ alpha *
        (eLpNorm F (ENNReal.ofReal p) (volume.restrict (Qn n))).toReal := by
      filter_upwards [hsmall,hm] with n hn hPn
      have hs : sSup ((fun P => max (u P) 0) '' kineticBoundary
          (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)) ≤ M + ε := by
        apply csSup_le ((borel_kineticBoundary_nonempty _ _
          (borelInnerRadius_pos R hR n)).image (fun P => max (u P) 0))
        rintro _ ⟨Z,hZ,rfl⟩
        exact hboundary (borelInnerDelta R n) (borelInnerDelta_valid R hR n).1
          (borelInnerDelta_valid R hR n).2 hn Z hZ
      have hi := hinner n P (subset_closure hPn)
      linarith only [hi,hs]
    have hu :=
      ge_of_tendsto ((tendsto_const_nhds (x := M + ε)).add htCoeff) hb
    linarith only [hu]
  exact le_on_closure hinterior hcont continuousOn_const
end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory Filter
open scoped MatrixOrder Matrix.Norms.Elementwise Topology ENNReal
/-- The coefficient limit preserves the complete source estimate on a fixed inner cylinder. -/
theorem borel_smooth_inner_limit {d : ℕ} (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (p : ℝ) (hp : 1 ≤ p) (alpha C₀ : ℝ) (localised : Bool)
    (hsmooth : BorelSmoothEstimate (d := d) lam Lam p alpha C₀ localised)
    (A : CoefficientField d) (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (C : ℕ → CoefficientField d)
    (hC : ∀ j, IsSmoothCoefficient (C j) ∧ IsSymmetricCoefficient (C j) ∧
      HasLowerEllipticity lam (C j) ∧ HasUpperEllipticity Lam (C j))
    (hc : ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)),
      Tendsto (fun j => coefficientAt (C j) z) atTop (𝓝 (coefficientAt A z)))
    {D : Set (KineticPoint d)} (u f : KineticPoint d → ℝ) (hreg : IsKineticC112On u D)
    (P₁ : KineticPoint d) (r : ℝ) (hr : 0 < r)
    (hK : IsCompact (closure (backwardCylinder P₁ r)))
    (hKD : closure (backwardCylinder P₁ r) ⊆ D) (hf : Measurable f)
    (hLp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₁ r)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₁ r)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₁ r), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) + C₀ * r ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₁ r))).toReal := by
  classical
  let Q := backwardCylinder P₁ r
  let K := closure Q
  let H := kineticVelocityHessian u
  have hH : ContinuousOn H K := hreg.continuousOn_kineticVelocityHessian.mono hKD
  let Hext := K.indicator H
  let e := fun j => borelCoefficientError (C j) A Hext
  have he0 j P : 0 ≤ e j P := abs_nonneg _
  have hQ : IsOpen Q := isOpen_backwardCylinder P₁ r hr
  have hQK : Q ⊆ K := subset_closure
  have hregQ := comparison_regular_mono hreg (hQK.trans hKD)
  have hcontK := hreg.continuousOn.mono hKD
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hHext : Measurable Hext :=
    hH.measurable_piecewise continuousOn_const hK.measurableSet
  have hproj : Measurable (fun P : KineticPoint d => (P.time,P.velocity)) :=
    (continuous_time.prodMk continuous_velocity).measurable
  have hA := hBorel.comp hproj
  have hem j : Measurable (e j) := by
    have hCs : Continuous (coefficientAt (C j)) := (hC j).1.continuous
    have hs : Measurable (fun P : KineticPoint d =>
        matrixContraction (C j P.time P.velocity - A P.time P.velocity) (Hext P)) := by
      unfold matrixContraction
      exact Finset.measurable_fun_sum _ fun i _ =>
        Finset.measurable_fun_sum _ fun k _ =>
          (((hCs.measurable.comp hproj).eval.eval).sub hA.eval.eval).mul hHext.eval.eval
    exact continuous_abs.measurable.comp hs
  have heq j : e j =ᵐ[volume.restrict K] borelCoefficientError (C j) A H := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with P hP
    simp only [e,borelCoefficientError,Hext,indicator_of_mem hP]
  obtain ⟨_,hmraw,htraw⟩ := borel_inner_error hlam hLam A hBorel hlo hhi C hC hc K hK H hH
    (lt_of_lt_of_le zero_lt_one hp)
  have hmK j : MemLp (e j) (ENNReal.ofReal p) (volume.restrict K) :=
    (hmraw j).ae_eq (heq j).symm
  have hμ : volume.restrict Q ≤ volume.restrict K := Measure.restrict_mono_set volume hQK
  have hme j : MemLp (e j) (ENNReal.ofReal p) (volume.restrict Q) := (hmK j).mono_measure hμ
  have hte : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
      (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    have htK : Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p)
        (volume.restrict K)).toReal) atTop (𝓝 0) := by
      simpa only [eLpNorm_congr_ae (heq _)] using htraw
    apply squeeze_zero (fun j => ENNReal.toReal_nonneg) _ htK
    intro j
    exact ENNReal.toReal_mono (hmK j).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  let F := borelSource localised u f
  let G := fun j => borelSource localised u (f + e j)
  have hFp := borelSource_memLp hQ localised u f hregQ.continuousOn hLp
  have hpert j : MemLp (fun P => max ((f + e j) P) 0) (ENNReal.ofReal p)
      (volume.restrict Q) := by
    apply (hLp.add (hme j)).of_le ((hf.add (hem j)).sup measurable_const).aestronglyMeasurable
    filter_upwards with P
    change ‖max (f P + e j P) 0‖ ≤ ‖max (f P) 0 + e j P‖
    simp only [norm_of_nonneg (le_max_right _ _),
      norm_of_nonneg (add_nonneg (le_max_right _ _) (he0 j P))]
    exact max_le (by linarith only [le_max_left (f P) 0])
      (add_nonneg (le_max_right (f P) 0) (he0 j P))
  have hGp j := borelSource_memLp hQ localised u (f + e j) hregQ.continuousOn (hpert j)
  have htG := borel_source_norm_tendsto hp F G e hFp hme
    (fun j => (hGp j).aestronglyMeasurable)
    (Eventually.of_forall (borelSource_nonneg localised u f))
    (fun j => Eventually.of_forall (borelSource_nonneg localised u (f + e j)))
    (fun j => Eventually.of_forall (he0 j))
    (fun j => Eventually.of_forall fun P => borelSource_error_le localised u f P (he0 j P))
    hte
  have hineq j : ∀ P ∈ K, u P ≤ sSup ((fun P => max (u P) 0) '' kineticBoundary P₁ r) +
      C₀ * r ^ alpha * (eLpNorm (G j) (ENNReal.ofReal p) (volume.restrict Q)).toReal := by
    apply hsmooth (C j) (hC j).1 (hC j).2.1 (hC j).2.2.1 (hC j).2.2.2
      P₁ r hr u (f + e j) hcontK hregQ (hf.add (hem j)) (hpert j)
    filter_upwards [hsub,ae_restrict_mem hQ.measurableSet] with P hsubP hP
    have heP : e j P = borelCoefficientError (C j) A H P := by
      simp only [e,borelCoefficientError,Hext,indicator_of_mem (hQK hP)]
    have hdiff := borel_backwardOperator_sub (C j) A u P
    have hab := neg_le_abs (matrixContraction
      (C j P.time P.velocity - A P.time P.velocity) (H P))
    dsimp only [borelCoefficientError,H] at heP
    change backwardOperatorOfTimeVelocityCoefficient (C j) u P ≤ f P + e j P
    rw [heP]
    linarith only [hdiff,hsubP,hab]
  intro P hP
  exact ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul htG))
    (Eventually.of_forall fun j => hineq j P hP)
end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
open scoped MatrixOrder
/-- Source lemma Lemma 6.4, class (a), with C₀ fixed before all coefficient and solution data. -/
theorem kinetic_abp_smooth_to_borel {d : ℕ}
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (p : ℝ) (hp : 1 ≤ p) (alpha C₀ : ℝ) (localised : Bool)
    (hsmoothEstimate :
      ∀ A : CoefficientField d,
        IsSmoothCoefficient A → IsSymmetricCoefficient A →
        HasLowerEllipticity lam A → HasUpperEllipticity Lam A →
        ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
        ∀ u f : KineticPoint d → ℝ,
        ContinuousOn u (closure (backwardCylinder P₀ R)) →
        IsKineticC112On u (backwardCylinder P₀ R) →
        Measurable f → MemLp (fun P => max (f P) 0)
          (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
        (∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
          backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) →
        ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
          sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) +
          C₀ * R ^ alpha * (eLpNorm (borelSource localised u f)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R))).toReal)
    (A : CoefficientField d) (hBorel : IsBorelCoefficient A)
    (hsymm : IsSymmetricCoefficient A)
    (hlo : HasLowerEllipticityAE lam A) (hhi : HasUpperEllipticityAE Lam A)
    (P₀ : KineticPoint d) (R : ℝ) (hR : 0 < R)
    (u f : KineticPoint d → ℝ)
    (hcont : ContinuousOn u (closure (backwardCylinder P₀ R)))
    (hreg : IsKineticC112On u (backwardCylinder P₀ R))
    (hf : Measurable f) (hLp : MemLp (fun P => max (f P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
    (hsub : ∀ᵐ P ∂(volume.restrict (backwardCylinder P₀ R)),
      backwardOperatorOfTimeVelocityCoefficient A u P ≤ f P) :
    ∀ P ∈ closure (backwardCylinder P₀ R), u P ≤
      sSup ((fun P => max (u P) 0) '' kineticBoundary P₀ R) + C₀ * R ^ alpha *
      (eLpNorm (borelSource localised u f) (ENNReal.ofReal p)
        (volume.restrict (backwardCylinder P₀ R))).toReal := by
  obtain ⟨C,hC,hc⟩ := borel_coefficient_approximation lam Lam hlam hLam A hBorel hsymm hlo hhi
  apply borel_boundary_limit p hp alpha C₀ localised P₀ R hR u f hcont hLp
  intro n P hP
  have hk := isCompact_closure_reflected_innerCylinder P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  have hKD := closure_reflected_innerCylinder_subset P₀ R hR (borelInnerDelta R n)
    (borelInnerDelta_valid R hR n).1 (borelInnerDelta_valid R hR n).2
  rw [kineticReflection_image_innerCylinder] at hk hKD
  have hμ := Measure.restrict_mono_set volume (subset_closure.trans hKD)
  exact borel_smooth_inner_limit lam Lam hlam hLam p hp alpha C₀ localised hsmoothEstimate
    A hBorel hlo hhi C hC hc u f hreg (borelInnerCentre P₀ R n) (borelInnerRadius R hR n)
    (borelInnerRadius_pos R hR n) hk hKD hf (hLp.mono_measure hμ)
    (hsub.filter_mono (ae_mono hμ)) P hP
end

end HypoellipticAleksandrov.KineticAleksandrov
