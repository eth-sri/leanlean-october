module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.GaussianBarrierVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsRegularity

/-! # From a localised Aleksandrov estimate to admissibility

A smooth comparison test has bounded source on compact cylinders for any a.e.
uniformly elliptic coefficient. Apply the localised estimate to the difference
between the test and a homogeneous solution, with either sign. -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Set Holder TheoremA Parabolic Evolution
open scoped MatrixOrder Matrix.Norms.Elementwise ENNReal
variable {d : ℕ} {A : FullKineticCoefficient d} {lam Lam p : ℝ}

private theorem backward_eq_forward (A : FullKineticCoefficient d) u P :
    backwardOperator A u P = forwardKineticOperator (-A) u P := by
  simp [backwardOperator, forwardKineticOperator, fullKineticCoefficientAt,
    matrixContraction_neg_left, sub_eq_add_neg]

theorem admissible_of_localised {O} (hO : IsOpen O) {u : KineticPoint d → ℝ}
    (hu : IsKineticC112On u O)
    (heq : ∀ᵐ P ∂volume.restrict O, backwardOperator A u P = 0)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hA : Measurable (fullKineticCoefficientAt A))
    (hlo : ∀ᵐ P ∂volume, lam • 1 ≤ fullKineticCoefficientAt A P)
    (hhi : ∀ᵐ P ∂volume, fullKineticCoefficientAt A P ≤ Lam • 1)
    {C : ℝ} (hestimate : ∀ P₀ R, 0 < R → ∀ (f v : KineticPoint d → ℝ),
      Measurable (fun P : backwardCylinder P₀ R => f P) →
      ContinuousOn v (closure (backwardCylinder P₀ R)) →
      IsKineticC112On v (backwardCylinder P₀ R) →
      (∀ᵐ P ∂volume.restrict (backwardCylinder P₀ R), backwardOperator A v P ≤ f P) →
      MemLp (fun P => max (f P) 0) (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)) →
      ∀ P ∈ closure (backwardCylinder P₀ R), v P ≤
        sSup ((fun P => max (v P) 0) '' kineticBoundary P₀ R) + C * R ^ (2 - (4 * d + 2) / p) *
          (eLpNorm ({P | 0 < v P}.indicator (fun P => max (f P) 0)) (ENNReal.ofReal p)
            (volume.restrict (backwardCylinder P₀ R))).toReal) : IsAdmissibleSolution A O p C u := by
  simp only [backward_eq_forward] at heq
  have hsup (w : KineticPoint d → ℝ) (hw : IsKineticC112On w O)
      (heqw : ∀ᵐ P ∂volume.restrict O, forwardKineticOperator (-A) w P = 0) :
      IsAdmissibleSupersolution A O p C w := by
    refine ⟨hw.continuousOn, ?_⟩
    intro P₀ R hR hQ ψ hψ
    let Q := backwardCylinder P₀ R
    let f := backwardOperator A ψ
    have hq := (isOpen_backwardCylinder P₀ R hR).measurableSet
    have hj : IsKineticC112On ψ (closure Q) := by
      obtain ⟨U, hU, hQU, hs⟩ := hψ
      apply comparison_regular_mono _ hQU
      apply isKineticC112On_of_contDiffOn hU
      exact hs.comp (evolutionProdCLE d).contDiff.contDiffOn fun x hx =>
        ⟨evolutionHomeomorph d x, hx, rfl⟩
    have hc : ContinuousOn (fun P => kineticTimeDerivative ψ P +
        PDE.vecDot P.velocity (kineticPositionGradient ψ P)) (closure Q) := by
      apply hj.continuousOn_kineticTimeDerivative.add
      exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp
        continuous_velocity).continuousOn.mul ((continuous_apply i).comp_continuousOn
          hj.continuousOn_kineticPositionGradient)
    have hh := hj.continuousOn_kineticVelocityHessian
    have hm : Measurable (fun P : Q => f P) := by
      refine (hc.mono (subset_closure (s := Q))).domRestrict.measurable.sub ?_
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hA).comp
          measurable_subtype_coe).mul (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
          (hh.mono (subset_closure (s := Q))).domRestrict.measurable)
    have hlp : MemLp (fun P => max (f P) 0) (ENNReal.ofReal p) (volume.restrict Q) := by
      have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa [Q] using volume_backwardCylinder_lt_top P₀ hR⟩
      have hn : ContinuousOn (fun P => borelFrobeniusNorm (kineticVelocityHessian ψ P)) (closure Q) := by
        simp_rw [borelFrobeniusNorm_eq]
        exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
          ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hh)).pow 2).sqrt
      obtain ⟨B, hB⟩ := (isCompact_closure_backwardCylinder P₀ R hR).exists_bound_of_continuousOn
        (hc.abs.add (continuousOn_const.mul hn : ContinuousOn (fun P =>
          Real.sqrt d * Lam * borelFrobeniusNorm (kineticVelocityHessian ψ P)) _))
      apply MemLp.of_bound ((measurable_source_indicator hq _ (hm.max measurable_const)).aestronglyMeasurable.restrict.congr
        (source_indicator_ae_eq hq _)) (max B 0)
      filter_upwards [ae_restrict_mem hq, ae_restrict_of_ae hlo, ae_restrict_of_ae hhi] with P hP hl hu
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le_max_right
      refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
      refine le_trans (add_le_add le_rfl ((borel_matrix_contraction_le _ _).trans
        (mul_le_mul_of_nonneg_right (borel_frobenius_norm_le hlam hLam hl hu) (by rw [borelFrobeniusNorm_eq]; positivity)))) ?_
      exact (le_abs_self _).trans (hB P (subset_closure hP))
    have hQQ := subset_closure.trans hQ
    have hwr := comparison_regular_mono hw hQQ
    have hpr := comparison_regular_mono hj subset_closure
    have hneg := comparison_regular_const_mul hwr (-1)
    have hb := hestimate P₀ R hR f (fun P => ψ P - w P) hm
      (hj.continuousOn.sub (hw.continuousOn.mono hQ)) (by
        simpa [sub_eq_add_neg] using comparison_regular_add hpr hneg) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hQQ heqw, ae_restrict_mem hq] with P he hP
        have hadd := comparison_forwardOperator_add hpr hneg (-A) hP
        have hmul := comparison_forwardOperator_const_mul hwr (-1) (-A) hP
        simp only [neg_one_mul, ← sub_eq_add_neg] at hadd hmul
        unfold f
        rw [backward_eq_forward, backward_eq_forward, hadd, hmul, he]
        simp) hlp
    apply csSup_le ((Covering.cylinder_nonempty P₀ hR).closure.image _)
    rintro _ ⟨P, hP, rfl⟩
    simpa only [sub_pos, localizedSource, f] using hb P hP
  refine ⟨hsup u hu heq, hsup _ (by simpa using comparison_regular_const_mul hu (-1)) ?_⟩
  filter_upwards [heq, ae_restrict_mem hO.measurableSet] with P he hP
  simpa only [neg_one_mul, he, neg_zero] using comparison_forwardOperator_const_mul hu (-1) (-A) hP

end HypoellipticAleksandrov.KineticAleksandrov
