module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.DensityFromTests
public import HypoellipticAleksandrov.KineticAleksandrov.SourceProblem.LocalizedBound
public import HypoellipticAleksandrov.KineticAleksandrov.SourceProblem.WholeSpaceLocalization
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Order.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Supremum absorption in the whole-space occupation estimate

This elementary lemma is the final algebraic step after the localized comparison.
It does not assert that comparison for the occupation potential.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open Set

/-- A uniform half-supremum bound absorbs to twice the source bound. -/
theorem wholeSpace_absorb {α} {A : Set α} {W} {M : ℝ}
    (hne : A.Nonempty)
    (hpoint : ∀ x ∈ A, W x ≤ M + sSup (W '' A) / 2) :
    sSup (W '' A) ≤ 2 * M := by
  have hsup := by
    apply csSup_le (hne.image W)
    rintro _ ⟨x, hx, rfl⟩
    exact hpoint x hx
  linarith only [hsup]

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-! # The whole-space occupation source bound -/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic SectionTwo Set
open scoped Matrix.Norms.Elementwise
variable {d : ℕ}

/-- The uniform whole-space source estimate and its ball comparison. -/
theorem occupation_whole_space_bound
    (hd : 0 < d) lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 ≤ C ∧
      ∀ B (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => 0)
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (F : TimeVelocity d → ℝ) (_hF0 : ∀ q, 0 ≤ F q)
        (_hFs : ContDiff ℝ (⊤ : ℕ∞) F) (_hFc : HasCompactSupport F)
        (_hFsupp : tsupport F ⊆ Ioo 0 1 ×ˢ univ),
        let W := parabolicDuhamelPotential K MeasurableSet.univ 1 F
        let H := sSup (W '' (Icc 0 1 ×ˢ univ))
        (∀ α, 0 ≤ α → α < 1 → ∀ vStar R,
          0 < R → R ^ 2 = max 1 (4 * d * Lam) →
          ∃ V,
            IsClassicalBackwardDirichletSolution α 1 (PDE.euclideanBall vStar R) B
              (fun _ _ => 0) (fun _ _ => 0) (fun r v => -F (r, v))
              (fun _ => 0) (fun _ => 0) V ∧
            (∀ q ∈ scalarParabolicClosedCylinder α 1 (PDE.euclideanBall vStar R),
              W q ≤ V q + H *
                ((∑ i, (q.2 i - vStar i) ^ 2) + 2 * d * Lam * (1 - q.1)) / R ^ 2) ∧
            (2 * d * Lam * (1 - α)) / R ^ 2 ≤ 1 / 2) ∧
        H ≤ C * parabolicLpNorm d F := by
  obtain ⟨C, hC0, hbound⟩ := localizedBound_direct hd hlam hLam
  let R := Real.sqrt (max 1 (4 * (d : ℝ) * Lam))
  have hm : 0 < max 1 (4 * (d : ℝ) * Lam) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR : 0 < R := Real.sqrt_pos.mpr hm
  have hRsq := Real.sq_sqrt hm.le
  let M := C * R ^ ((d : ℝ) / ((d : ℝ) + 1))
  have hM : 0 ≤ M := mul_nonneg hC0 (Real.rpow_nonneg hR.le _)
  refine ⟨2 * M, by positivity, ?_⟩
  intro B hB S K _hreal hP F hF0 hFs hFc hFsupp
  let W := parabolicDuhamelPotential K MeasurableSet.univ 1 F
  let H := sSup (W '' (Icc (0 : ℝ) 1 ×ˢ univ))
  have hloc := wholeSpace_localization_direct hd hB K hP F hF0 hFs hFc hFsupp
  refine ⟨?_, ?_⟩
  · exact hloc
  · have hnorm : 0 ≤ parabolicLpNorm d F := ENNReal.toReal_nonneg
    have hpoint : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ univ,
        W q ≤ M * parabolicLpNorm d F + H / 2 := by
      intro q hq
      by_cases ht : q.1 = 1
      · have hzero : W q = 0 :=
        parabolicDuhamelPotential_eq_zero_of_terminal_le K MeasurableSet.univ
          1 F q ht.ge
        have hpot := occupation_potential hB K hP F hF0 hFs hFc hFsupp
        have hH0 := (hpot.1 (0, 0)).trans
          (le_csSup hpot.2.1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩)
        rw [hzero]
        positivity
      · have htlt := lt_of_le_of_ne hq.1.2 ht
        obtain ⟨V, hV, hcmp, hhalf⟩ := hloc q.1 hq.1.1 htlt q.2 R hR hRsq
        have hqc : q ∈ scalarParabolicClosedCylinder q.1 1
            (PDE.euclideanBall q.2 R) := ⟨⟨le_rfl, hq.1.2⟩, (by
              apply subset_closure
              change _ < R ^ 2
              simpa using sq_pos_of_pos hR)⟩
        have hc := hcmp q hqc
        have hv := (hbound B hB.2.2.2.1 (sectionTwoCoefficient_smooth hB)
          hB.2.2.2.2.1 hB.2.2.2.2.2 F hF0 hFs hFc hFsupp q.1 hq.1.1 htlt
          q.2 R hR hRsq V hV q hqc).2
        have hpot := occupation_potential hB K hP F hF0 hFs hFc hFsupp
        have hh := mul_le_mul_of_nonneg_left hhalf ((hpot.1 (0, 0)).trans
          (le_csSup hpot.2.1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩))
        simp only [occupationQuadratic, sub_self, zero_pow (by norm_num : 2 ≠ 0),
          Finset.sum_const_zero, zero_add] at hc
        rw [mul_div_assoc] at hc
        linarith
    have hsup := wholeSpace_absorb
      (show (Icc (0 : ℝ) 1 ×ˢ (univ : Set (PDE.Vec d))).Nonempty from
        ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩⟩) hpoint
    nlinarith [hsup]

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Intermediate density exponents on an infinite slab

An elementary interpolation estimate uses the split at unit size after normalization.
Unlike finite-measure exponent comparison, it applies to the infinite-volume slab.
The factor two is harmless since the occupation conditions leaves its constants unspecified.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

/-- Unit `L¹` and `Lʳ` bounds imply a uniform bound at every intervening exponent. -/
theorem memLp_intermediate_of_unit_bounds {r γ} (hr : 1 < r)
    (hγ : 1 ≤ γ) (hγr : γ ≤ r) (h1 : MemLp g 1 μ)
    (hrLp : MemLp g (ENNReal.ofReal r) μ)
    (h1n : (eLpNorm g 1 μ).toReal ≤ 1)
    (hrn : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ 1) :
    MemLp g (ENNReal.ofReal γ) μ ∧
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal ≤ 2 := by
  have hγpos := zero_lt_one.trans_le hγ
  have hrpos := zero_lt_one.trans hr
  have hgr := by
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      memLp_one_iff_integrable.1 (hrLp.norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.2 hrpos)) ENNReal.ofReal_ne_top)
  have hg1 := (memLp_one_iff_integrable.1 h1).norm
  have hpoint x : ‖g x‖ ^ γ ≤ ‖g x‖ + ‖g x‖ ^ r := by
    by_cases hx : ‖g x‖ ≤ 1
    · exact (Real.rpow_le_self_of_le_one (norm_nonneg _) hx hγ).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hγr).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have hgγ :=
    (hg1.add hgr).mono'
      ((Real.continuous_rpow_const hγpos.le).comp_aestronglyMeasurable h1.aestronglyMeasurable.norm) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpoint x)
  have hγLp := by
    apply (integrable_norm_rpow_iff h1.aestronglyMeasurable
      (ne_of_gt (ENNReal.ofReal_pos.2 hγpos)) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hγpos.le] using hgγ
  have hint := by
    calc
      _ ≤ ∫ x, ‖g x‖ + ‖g x‖ ^ r ∂μ := integral_mono hgγ (hg1.add hgr) hpoint
      _ = (eLpNorm g 1 μ).toReal +
          (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r := by
        rw [integral_add hg1 hgr,
          ← PDE.toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm hrpos hrLp]
        have heq := PDE.toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm zero_lt_one (by simpa using h1)
        simpa using congrArg (· + (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r)
          heq.symm
      _ ≤ 2 := by
        have hb := by
          simpa using Real.rpow_le_rpow ENNReal.toReal_nonneg hrn hrpos.le
        linarith
  refine ⟨hγLp, ?_⟩
  refine (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by norm_num) hγpos).mp ?_
  rw [PDE.toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm hγpos hγLp]
  exact hint.trans (Real.self_le_rpow_of_one_le (by norm_num) hγ)

/-- Multiplication by a scalar scales the real `Lp` norm by its absolute value. -/
theorem toReal_eLpNorm_const_mul c f p (μ : Measure α) :
    (eLpNorm (fun x => c * f x) p μ).toReal = |c| * (eLpNorm f p μ).toReal := by
  change (eLpNorm (c • f) p μ).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

/-- Two endpoint bounds of size `A` give an intermediate bound of size `2A`, even
when the reference measure has infinite mass. -/
theorem memLp_intermediate_of_bounds {r γ A} (hr : 1 < r)
    (hγ : 1 ≤ γ) (hγr : γ ≤ r) (hA : 0 ≤ A) (h1 : MemLp g 1 μ)
    (hrLp : MemLp g (ENNReal.ofReal r) μ)
    (h1n : (eLpNorm g 1 μ).toReal ≤ A)
    (hrn : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ A) :
    MemLp g (ENNReal.ofReal γ) μ ∧
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal ≤ 2 * A := by
  rcases hA.eq_or_lt with hAz | hAp
  · have hn : eLpNorm g (ENNReal.ofReal γ) μ = 0 := by
      rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff one_ne_zero).mp (by
        apply (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm
          (h1n.trans (by rw [← hAz])) ENNReal.toReal_nonneg) |>.resolve_right
          h1.eLpNorm_ne_top))]
      simp
    refine ⟨by rw [memLp_iff, hn]; exact ENNReal.zero_lt_top, ?_⟩
    rw [hn, ENNReal.toReal_zero, ← hAz, mul_zero]
  · let f := fun x => A⁻¹ * g x
    have hfn p (hn : (eLpNorm g p μ).toReal ≤ A) :
        (eLpNorm f p μ).toReal ≤ 1 := by
      rw [toReal_eLpNorm_const_mul, abs_of_pos (inv_pos.mpr hAp)]
      bound
    obtain ⟨hfγ, hfγn⟩ := memLp_intermediate_of_unit_bounds hr hγ hγr (h1.const_mul _) (hrLp.const_mul _)
      (hfn 1 h1n) (hfn _ hrn)
    have heq : (A * f ·) = g := by
      grind
    refine ⟨heq ▸ hfγ.const_mul A, ?_⟩
    rw [← heq, toReal_eLpNorm_const_mul, abs_of_pos hAp]
    exact (mul_le_mul_of_nonneg_left hfγn hAp.le).trans_eq (mul_comm A 2)

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# The projected unit-time occupation measure

This is the velocity marginal of the Section 2 product-kernel Green construction,
with initial state `(v,0)` and positive elapsed times strictly below one. Its defining
bounded-test integral is exactly the right-hand side of `IsOccupationDensity`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set SectionTwo
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory

variable {d : ℕ}

/-- Pull back the first marginal along the literal unit-time occupation queries. -/
def unitOccupationKernel (K : WholeKernel d) :
    ProbabilityTheory.Kernel (PDE.Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) (PDE.Vec d) :=
  K.firstMarginal.comap (fun q => wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0) (by
    apply Measurable.subtype_mk
    change Measurable (fun q : PDE.Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ)) =>
      (0, (q.2.1, (q.1, 0))))
    fun_prop)

/-- The pulled-back velocity kernel is finite. -/
instance unitOccupationKernel_finite (K : WholeKernel d) :
    ProbabilityTheory.IsFiniteKernel (unitOccupationKernel K) := by
  unfold unitOccupationKernel MovingFiberKernel.firstMarginal
  infer_instance

/-- The product-kernel measure has mass at most the initial mass. -/
theorem unitOccupationProduct_mass_le (K : WholeKernel d) ρ
    [IsFiniteMeasure ρ] :
    ((ρ.prod (elapsedVolume (ENNReal.ofReal 1))).compProd
      (unitOccupationKernel K)) univ ≤ ρ univ := by
  rw [Measure.compProd_apply MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ q, 1 ∂ρ.prod (elapsedVolume (ENNReal.ofReal 1)) :=
      lintegral_mono fun q => by
          change K.firstMarginal (wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0) univ ≤ 1
          rw [K.firstMarginal_apply _ _ MeasurableSet.univ]
          exact K.mass_le_one (wholeSpaceQuery 0 q.2.1 q.2.2.1.le q.1 0)
    _ = ρ univ := by
      rw [lintegral_const, one_mul, ← univ_prod_univ, Measure.prod_prod]
      have he : elapsedVolume (ENNReal.ofReal 1) univ = 1 := by
        rw [elapsedVolume_univ 1 zero_lt_one, ENNReal.ofReal_one]
      rw [he, mul_one]

/-- The unprojected product-kernel occupation measure is finite. -/
instance unitOccupationProduct_finite (K : WholeKernel d) (ρ : Measure (PDE.Vec d))
    [IsFiniteMeasure ρ] :
    IsFiniteMeasure ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd
      (unitOccupationKernel K)) :=
  ⟨(unitOccupationProduct_mass_le K ρ).trans_lt (measure_lt_top ρ univ)⟩

/-- The unit-time occupation measure, with time and velocity in source order. -/
def unitOccupationMeasure (K : WholeKernel d) (ρ : Measure (PDE.Vec d)) :
    Measure (TimeVelocity d) :=
  ((ρ.prod (elapsedVolume (ENNReal.ofReal (1 : ℝ)))).compProd (unitOccupationKernel K)).map
    (fun q => (q.1.2.1, q.2))

/-- The projected occupation measure is finite for finite initial measures. -/
instance unitOccupationMeasure_finite (K : WholeKernel d) (ρ : Measure (PDE.Vec d))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (unitOccupationMeasure K ρ) := by
  unfold unitOccupationMeasure
  infer_instance

/-- Projected occupation integration is the full iterated first-marginal characterization. -/
theorem integral_unitOccupationMeasure (K : WholeKernel d) ρ
    [IsFiniteMeasure ρ] φ (hφ : Measurable φ)
    (hφb : ∃ M : ℝ, ∀ q, |φ q| ≤ M) :
    (∫ q, φ q ∂unitOccupationMeasure K ρ) =
      ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal 1),
        ∫ w, φ (τ.1, w) ∂K.firstMarginal
          (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal 1) ∂ρ := by
  obtain ⟨M, hM⟩ := hφb
  let ψ : (PDE.Vec d × ElapsedTime (ENNReal.ofReal 1)) × PDE.Vec d → ℝ :=
    fun q => φ (q.1.2.1, q.2)
  have hi : Integrable ψ ((ρ.prod (elapsedVolume (ENNReal.ofReal 1))).compProd
      (unitOccupationKernel K)) :=
    (integrable_const M).mono' (hφ.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hM _)
  rw [unitOccupationMeasure, integral_map (by fun_prop) hφ.aestronglyMeasurable]
  rw [Measure.integral_compProd hi]
  exact (integral_prod _ hi.integral_compProd).trans (by
    simp [unitOccupationKernel, ψ])

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Occupation integration and the parabolic potential

The projected measure's smooth-source pairing is the initial-measure integral of the
Duhamel potential at time zero. The endpoint conjugate norm is exactly the source ABP norm.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set SectionTwo
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal

variable {d : ℕ}

section
variable (hd : 0 < d)
include hd

/-- The endpoint density exponent is strictly greater than one in positive dimension. -/
theorem occupation_endpoint_gt_one : 1 < ((d : ℝ) + 1) / d := (lt_div_iff₀ (by exact_mod_cast hd)).2 (by linarith)

/-- The endpoint conjugate exponent is exactly `d+1`. -/
theorem occupation_endpoint_conjugate :
    ((d + 1) / d) / (((d + 1) / d) - 1) = (d : ℝ) + 1 := by
  field_simp
  ring

end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-!
# Deriving unit-time occupation density from the exact whole-space source estimate

The conditional premise is the complete whole-space estimate, including its
ball comparison clause. Absolute continuity and all density norm bounds are derived here.
The constant precedes the coefficient field, realization, kernel, and initial measure.
-/

/-!
# The unit-time occupation duality

The whole-space source estimate is consumed at its complete form. The smooth-test
density theorem proves absolute continuity internally; one density works at every exponent.
The only analytic inputs are the explicit hypotheses of Hörmander's hypoellipticity theorem
and classical Dirichlet solvability (Lieberman, Theorem 5.14).
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation

open MeasureTheory Set SectionTwo
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal

variable {d : ℕ}

/-- Unit-time occupation density with uniform constants and the full exponent range. -/
theorem occupation_duality
    (hd : 0 < d) lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ B (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0)
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => 0)
          MeasurableSet.univ (zIndependentCoefficient B) K)
        ρ [IsFiniteMeasure ρ],
        ∃ g, IsOccupationDensity K 0 1 ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo 0 1 ×ˢ univ)) ∧
            occupationLpNorm 1 γ g ≤ C γ * (ρ univ).toReal :=
              by
                have hWhole := occupation_whole_space_bound hd lam Lam hlam hLam
                obtain ⟨C₀, hC₀, hWhole⟩ := hWhole
                refine ⟨fun _ => 2 * (C₀ + 1), fun _ _ _ => by positivity, ?_⟩
                intro B hB S K hreal hP ρ _
                let M := (ρ univ).toReal
                have hM : 0 ≤ M := ENNReal.toReal_nonneg
                have htest : ∀ F : TimeVelocity d → ℝ,
                    ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
                    tsupport F ⊆ Ioo (0 : ℝ) 1 ×ˢ univ → (∀ q, 0 ≤ F q) →
                    (∫ q, F q ∂unitOccupationMeasure K ρ) ≤ C₀ * M *
                      (eLpNorm F (ENNReal.ofReal
                        (((d : ℝ) + 1) / d / (((d : ℝ) + 1) / d - 1)))
                        (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ))).toReal := by
                  intro F hFs hFc hFsupp hF0
                  have hpot := occupation_potential hB K hP F hF0 hFs hFc hFsupp
                  have hb v :=
                    (le_csSup hpot.2.1 ⟨(0, v), ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩).trans
                      (hWhole B hB S K hreal hP F hF0 hFs hFc hFsupp).2
                  have integral_unitOccupationMeasure_eq_potential :
                    (∫ q, F q ∂unitOccupationMeasure K ρ) =
                    ∫ v, parabolicDuhamelPotential K MeasurableSet.univ 1 F (0, v) ∂ρ := by
                    have hFm := hFs.continuous.measurable
                    obtain ⟨M, hM⟩ := hFs.continuous.bounded_above_of_compact_support hFc
                    rw [integral_unitOccupationMeasure K ρ F hFm ⟨M, hM⟩]
                    apply integral_congr_ae
                    refine Filter.Eventually.of_forall fun v => ?_
                    change (∫ τ : ElapsedTime (ENNReal.ofReal 1),
                      ∫ w, F (τ.1, w) ∂K.firstMarginal
                        (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)
                      ∂elapsedVolume (ENNReal.ofReal 1)) =
                      parabolicDuhamelPotential K MeasurableSet.univ 1 F (0, v)
                    have hint (τ : ElapsedTime (ENNReal.ofReal 1)) :
                        (∫ w, F (τ.1, w) ∂K.firstMarginal
                          (wholeSpaceQuery 0 (0 + τ.1) (le_add_of_nonneg_right τ.2.1.le) v 0)) =
                        parabolicDuhamelIntegrand K MeasurableSet.univ F (0, v) τ.1 := by
                      rw [parabolicDuhamelIntegrand_of_valid K MeasurableSet.univ F (0, v) τ.1
                        ⟨τ.2.1.le, by rw [movingDomain_wholeSpace]; exact mem_univ v⟩,
                        parabolicSourceIntegral_eq_master K MeasurableSet.univ F 0 τ.1 τ.2.1.le
                          ⟨v, by rw [movingDomain_wholeSpace]; exact mem_univ v⟩
                          (hFm.comp (measurable_const.prodMk measurable_id))]
                      unfold MovingFiberKernel.firstMarginal
                      rw [ProbabilityTheory.Kernel.fst_apply,
                        integral_map (f := fun w => F (τ.1, w)) measurable_fst.aemeasurable
                        (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
                      simp [parabolicMasterIntegral, wholeSpaceQuery]
                    rw [integral_congr_ae (Filter.Eventually.of_forall hint)]
                    have htime : Measurable (parabolicDuhamelIntegrand K
                        MeasurableSet.univ F (0, v)) := (measurable_parabolicDuhamelIntegrand K MeasurableSet.univ
                        continuous_const F hFm).comp (measurable_const.prodMk measurable_id)
                    rw [integral_elapsed_eq 1 zero_lt_one _ htime]
                    exact (integral_Ioc_eq_integral_Ioo).symm
                  rw [integral_unitOccupationMeasure_eq_potential]
                  have hi := norm_integral_le_of_norm_le_const (μ := ρ)
                    (Filter.Eventually.of_forall (fun v => by
                      rw [Real.norm_of_nonneg (hpot.1 (0, v))]
                      exact hb v))
                  have hle :=
                    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, measureReal_def] using hi)
                  rw [show parabolicLpNorm d F = (eLpNorm F (ENNReal.ofReal ((d + 1) / d / ((d + 1) / d - 1))) (volume.restrict (Ioo 0 1 ×ˢ univ))).toReal from by
                      rw [occupation_endpoint_conjugate hd]
                      have he : ENNReal.ofReal (d + 1) = parabolicExponent d := by
                        simp [parabolicExponent, ENNReal.ofReal_add, Nat.cast_nonneg]
                      rw [he]
                      unfold parabolicLpNorm parabolicELpNorm
                      rw [← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
                        indicator_eq_self.2 (Function.support_subset_iff'.2 fun q hq =>
                          image_eq_zero_of_notMem_tsupport (fun h => hq (hFsupp h)))]] at hle
                  simpa only [mul_assoc, mul_left_comm, mul_comm] using hle
                obtain ⟨_hac, g, hgm, hg0, hgi, hgr, hgrn, hgmass, hgpair⟩ :=
                  exists_density_of_smooth_tests volume (unitOccupationMeasure K ρ)
                    (isOpen_Ioo.prod isOpen_univ) (by
                        rw [unitOccupationMeasure, Measure.map_apply (by fun_prop)
                          (measurableSet_Ioo.prod MeasurableSet.univ).compl]
                        have he : (fun q : (PDE.Vec d × ElapsedTime (ENNReal.ofReal (1 : ℝ))) × PDE.Vec d =>
                            (q.1.2.1, q.2)) ⁻¹'
                            (Ioo (0 : ℝ) 1 ×ˢ univ)ᶜ = ∅ := by
                          ext q
                          simp
                          exact ⟨q.1.2.2.1, ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp q.1.2.2.2)⟩
                        rw [he, measure_empty])
                    (occupation_endpoint_gt_one hd) (mul_nonneg hC₀ hM) htest
                have h1 :=
                  memLp_one_iff_integrable.2 hgi
                have hnormMass := by
                  have he := PDE.toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm zero_lt_one (by simpa using h1)
                  simp only [ENNReal.ofReal_one, Real.rpow_one] at he
                  have heq := by
                    funext q
                    exact Real.norm_of_nonneg (hg0 q)
                  rw [heq, hgmass] at he
                  exact he
                have h1n := ENNReal.toReal_mono (measure_ne_top ρ univ) (show unitOccupationMeasure K ρ univ ≤ ρ univ from by
                    rw [unitOccupationMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
                    exact unitOccupationProduct_mass_le K ρ)
                rw [← hnormMass] at h1n
                refine ⟨g, ⟨hgm, hg0, ?_⟩, ?_⟩
                · intro φ
                  obtain ⟨A, _hA, hφA⟩ := φ.exists_bound
                  exact (hgpair φ).trans (integral_unitOccupationMeasure K ρ φ φ.measurable ⟨A, hφA⟩)
                · intro γ hγ hγr
                  have hrA : (eLpNorm g (ENNReal.ofReal (((d : ℝ) + 1) / d))
                      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ))).toReal ≤ (C₀ + 1) * M :=
                    hgrn.trans (by nlinarith)
                  obtain ⟨hgγ, hgγn⟩ := memLp_intermediate_of_bounds (occupation_endpoint_gt_one hd)
                    hγ hγr (mul_nonneg (by positivity) hM) h1 hgr (h1n.trans (by nlinarith)) hrA
                  refine ⟨hgγ, ?_⟩
                  change (eLpNorm g (ENNReal.ofReal γ)
                    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ))).toReal ≤ _
                  simpa [mul_assoc] using hgγn

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
