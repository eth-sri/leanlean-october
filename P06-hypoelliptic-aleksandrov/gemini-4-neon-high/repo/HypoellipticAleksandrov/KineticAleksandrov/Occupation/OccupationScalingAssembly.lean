module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingCharacterization
public import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ResidualNorm

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE Real
open HypoellipticAleksandrov SectionTwo Set

section
open HypoellipticAleksandrov.Parabolic Scaling
section
variable {d : ℕ}

private theorem pastOpen_wholeSpace (τ : ℝ) :
    ParabolicProbe.scalarPastOpenCylinder (wholeSpace d) (fun _ => (0 : Vec d)) τ =
      {q : TimeVelocity d | q.1 < τ} := by
  ext q
  simp only [ParabolicProbe.scalarPastOpenCylinder, movingDomain_wholeSpace,
    mem_univ, and_true]

private theorem pastClosed_wholeSpace (τ : ℝ) :
    ParabolicProbe.scalarPastClosedCylinder (wholeSpace d) (fun _ => (0 : Vec d)) τ =
      {q : TimeVelocity d | q.1 ≤ τ} := by
  ext q
  simp only [ParabolicProbe.scalarPastClosedCylinder, movingDomain_wholeSpace,
    closure_univ, mem_univ, and_true]

/-- Classical scalar solutions pull back by the literal source radius scaling. -/
theorem occupation_scalarTerminal_pullback (σ₀ τ : ℝ)
    (r : {r : ℝ // 0 < r}) (B : CoefficientField d)
    (F : BoundedBorel (Vec d)) (V : TimeVelocity d → ℝ)
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
      (fun _ => (0 : Vec d)) (zIndependentCoefficient B) (σ₀ + r.1 ^ 2 * τ) F V) :
    ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
      (fun _ => (0 : Vec d))
      (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r)) τ
      (occupation_borelComap (fun v => r.1 • v)
        (continuous_const_smul r.1).measurable F)
      (V ∘ parabolicAffine σ₀ 0 r.1) := by
  have hmapO : MapsTo (parabolicAffine σ₀ (0 : Vec d) r.1)
      (ParabolicProbe.scalarPastOpenCylinder (wholeSpace d) (fun _ => 0) τ)
      (ParabolicProbe.scalarPastOpenCylinder (wholeSpace d) (fun _ => 0)
        (σ₀ + r.1 ^ 2 * τ)) := by
    intro q hq
    rw [pastOpen_wholeSpace] at hq ⊢
    change σ₀ + r.1 ^ 2 * q.1 < σ₀ + r.1 ^ 2 * τ
    simpa only [add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left hq (sq_pos_of_pos r.2)) σ₀
  have hmapC : MapsTo (parabolicAffine σ₀ (0 : Vec d) r.1)
      (ParabolicProbe.scalarPastClosedCylinder (wholeSpace d) (fun _ => 0) τ)
      (ParabolicProbe.scalarPastClosedCylinder (wholeSpace d) (fun _ => 0)
        (σ₀ + r.1 ^ 2 * τ)) := by
    intro q hq
    rw [pastClosed_wholeSpace] at hq ⊢
    change σ₀ + r.1 ^ 2 * q.1 ≤ σ₀ + r.1 ^ 2 * τ
    simpa only [add_comm] using
      add_le_add_left (mul_le_mul_of_nonneg_left hq (sq_nonneg r.1)) σ₀
  have hopen : IsOpen (ParabolicProbe.scalarPastOpenCylinder (wholeSpace d)
      (fun _ => (0 : Vec d)) (σ₀ + r.1 ^ 2 * τ)) := by
    rw [pastOpen_wholeSpace]
    exact isOpen_lt continuous_fst continuous_const
  have hreg := isScalarC12On_of_isOpen_contDiffOn_two hopen
    (hV.2.2.1.of_le (by simp))
  obtain ⟨-, hjet⟩ := KrylovEstimate.scalarC12On_affine_pullback hopen V hreg σ₀ 0 r.2
  refine ⟨?_, hV.2.1.comp
    (contDiff_infty_parabolicAffine σ₀ 0 r.1).continuous.continuousOn hmapC,
    hV.2.2.1.comp
      ((contDiff_infty_parabolicAffine σ₀ 0 r.1).of_le (by simp)).contDiffOn hmapO,
    ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := hV.1
    exact ⟨C, hC, fun q hq => hb _ (hmapC hq)⟩
  · intro q hq
    obtain ⟨ht, hh⟩ := hjet q (hmapO hq)
    have he := hV.2.2.2.1 (parabolicAffine σ₀ 0 r.1 q) (hmapO hq)
    unfold scalarParabolicOperator at he ⊢
    rw [ht, hh, matrixContraction_smul_right]
    simp only [Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero] at he ⊢
    change r.1 ^ 2 * scalarTimeDerivative V (parabolicAffine σ₀ 0 r.1 q) +
      r.1 ^ 2 * matrixContraction (B (σ₀ + r.1 ^ 2 * q.1) (0 + r.1 • q.2))
        (scalarSpatialHessian V (parabolicAffine σ₀ 0 r.1 q)) = 0
    change scalarTimeDerivative V (parabolicAffine σ₀ 0 r.1 q) +
      matrixContraction (B (σ₀ + r.1 ^ 2 * q.1) (0 + r.1 • q.2))
        (scalarSpatialHessian V (parabolicAffine σ₀ 0 r.1 q)) = 0 at he
    rw [← mul_add, he, mul_zero]
  · intro q hq
    have ht := hq.1
    have hterm : parabolicAffine σ₀ (0 : Vec d) r.1 q ∈
        ParabolicProbe.scalarTerminalClosure (wholeSpace d) (fun _ => 0)
          (σ₀ + r.1 ^ 2 * τ) := by
      exact ⟨by change σ₀ + r.1 ^ 2 * q.1 = _; rw [ht],
        by simp [movingDomain_wholeSpace]⟩
    have hh := hV.2.2.2.2.1 _ hterm
    simpa only [Function.comp_apply, occupation_borelComap_apply, parabolicAffine,
      zero_add] using hh
  · intro q hq
    have hf := hq.2
    simp only [movingDomain_wholeSpace, frontier_univ, mem_empty_iff_false] at hf

/-- Inverse-radius pullback preserves smooth compact scalar terminal data. -/
theorem occupation_scalarDatum_inverse (σ₀ τ : ℝ)
    (r : {r : ℝ // 0 < r}) (F : BoundedBorel (Vec d))
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum (wholeSpace d)
      (fun _ => (0 : Vec d)) τ F) :
    ParabolicProbe.IsSmoothCompactScalarTerminalDatum (wholeSpace d)
      (fun _ => (0 : Vec d)) (σ₀ + r.1 ^ 2 * τ)
      (occupation_borelComap (fun v => r.1⁻¹ • v)
        (continuous_const_smul r.1⁻¹).measurable F) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hF.1.comp (by fun_prop)
  · have hc : HasCompactSupport (F : Vec d → ℝ) := hF.2.1
    exact hc.comp_homeomorph (Homeomorph.smulOfNeZero r.1⁻¹ (inv_ne_zero r.2.ne'))
  · intro v _
    simp only [movingDomain_wholeSpace, mem_univ]

/-- Pulling the inverse datum back by the forward radius recovers the given datum. -/
theorem occupation_scalarDatum_cancel (r : {r : ℝ // 0 < r})
    (F : BoundedBorel (Vec d)) :
    occupation_borelComap (fun v => r.1 • v) (continuous_const_smul r.1).measurable
      (occupation_borelComap (fun v => r.1⁻¹ • v)
        (continuous_const_smul r.1⁻¹).measurable F) = F := by
  ext v
  simp only [occupation_borelComap_apply, smul_smul, inv_mul_cancel₀ r.2.ne', one_smul]

/-- Inverse radius and time origin undo coefficient rescaling. -/
theorem occupation_inverse_scaledCoefficient (σ₀ : ℝ)
    (r : {r : ℝ // 0 < r}) (B : CoefficientField d) :
    scaledCoefficient (scaledCoefficient B σ₀ 0 r) (-σ₀ / r.1 ^ 2) 0
      ⟨r.1⁻¹, inv_pos.mpr r.2⟩ = B := by
  funext σ v
  unfold scaledCoefficient
  congr 1
  · dsimp only
    rw [inv_pow]
    field_simp [r.2.ne']
    ring
  · simp only [zero_add, smul_smul, mul_inv_cancel₀ r.2.ne', one_smul]

end

/-- The inverse time origin sends the original terminal time back to the scaled one. -/
theorem occupation_inverse_terminalTime (σ₀ τ : ℝ) (r : {r : ℝ // 0 < r}) :
    -σ₀ / r.1 ^ 2 + (r.1⁻¹) ^ 2 * (σ₀ + r.1 ^ 2 * τ) = τ := by grind

section
variable {d : ℕ}

/-- An arbitrary scaled classical solution pushes back to the original coefficient. -/
theorem occupation_scalarTerminal_inverse (σ₀ τ : ℝ)
    (r : {r : ℝ // 0 < r}) (B : CoefficientField d)
    (F : BoundedBorel (Vec d)) (W : TimeVelocity d → ℝ)
    (hW : ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
      (fun _ => (0 : Vec d))
      (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r)) τ F W) :
    ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
      (fun _ => (0 : Vec d)) (zIndependentCoefficient B) (σ₀ + r.1 ^ 2 * τ)
      (occupation_borelComap (fun v => r.1⁻¹ • v)
        (continuous_const_smul r.1⁻¹).measurable F)
      (W ∘ parabolicAffine (-σ₀ / r.1 ^ 2) 0 r.1⁻¹) := by
  have ht := occupation_inverse_terminalTime σ₀ τ r
  have hW' : ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
      (fun _ => (0 : Vec d))
      (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r))
      (-σ₀ / r.1 ^ 2 + (r.1⁻¹) ^ 2 * (σ₀ + r.1 ^ 2 * τ)) F W := by
    rwa [ht]
  have hh := occupation_scalarTerminal_pullback (-σ₀ / r.1 ^ 2)
    (σ₀ + r.1 ^ 2 * τ) ⟨r.1⁻¹, inv_pos.mpr r.2⟩
    (scaledCoefficient B σ₀ 0 r) F W hW'
  rw [occupation_inverse_scaledCoefficient] at hh
  exact hh

/-- Inverse spacetime radius scaling cancels the forward affine map. -/
theorem occupation_inverse_forward (σ₀ : ℝ) (r : {r : ℝ // 0 < r})
    (q : TimeVelocity d) :
    parabolicAffine (-σ₀ / r.1 ^ 2) 0 r.1⁻¹ (parabolicAffine σ₀ 0 r.1 q) = q := by
  apply Prod.ext
  · change -σ₀ / r.1 ^ 2 + r.1⁻¹ ^ 2 * (σ₀ + r.1 ^ 2 * q.1) = q.1
    exact occupation_inverse_terminalTime σ₀ q.1 r
  · ext j
    change 0 + r.1⁻¹ * (0 + r.1 * q.2 j) = q.2 j
    simp only [zero_add, ← mul_assoc, inv_mul_cancel₀ r.2.ne', one_mul]

/-- A scalar terminal existence and uniqueness clause transports with the same operator family. -/
theorem occupation_scalarTerminalClause_scale (σ₀ : ℝ)
    (r : {r : ℝ // 0 < r}) (B : CoefficientField d)
    (Q : ParabolicOperatorFamily (wholeSpace d) (fun _ => (0 : Vec d)))
    (hQ : ∀ τ F, ParabolicProbe.IsSmoothCompactScalarTerminalDatum (wholeSpace d)
      (fun _ => (0 : Vec d)) τ F →
      ∃ V : TimeVelocity d → ℝ,
        ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
          (fun _ => (0 : Vec d)) (zIndependentCoefficient B) τ F V ∧
        (∀ σ hστ y, V (σ, y.1) = Q σ τ hστ (terminalPositionDatum F) y) ∧
        (∀ W : TimeVelocity d → ℝ,
          ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
            (fun _ => (0 : Vec d)) (zIndependentCoefficient B) τ F W →
          EqOn W V (ParabolicProbe.scalarPastClosedCylinder (wholeSpace d)
            (fun _ => (0 : Vec d)) τ))) :
    ∀ τ F, ParabolicProbe.IsSmoothCompactScalarTerminalDatum (wholeSpace d)
      (fun _ => (0 : Vec d)) τ F →
      ∃ V : TimeVelocity d → ℝ,
        ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
          (fun _ => (0 : Vec d))
          (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r)) τ F V ∧
        (∀ σ hστ y, V (σ, y.1) =
          occupation_pushParabolicFamily
            (KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r) Q σ τ hστ
            (terminalPositionDatum F) y) ∧
        (∀ W : TimeVelocity d → ℝ,
          ParabolicProbe.IsClassicalScalarTerminalSolution (wholeSpace d)
            (fun _ => (0 : Vec d))
            (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r)) τ F W →
          EqOn W V (ParabolicProbe.scalarPastClosedCylinder (wholeSpace d)
            (fun _ => (0 : Vec d)) τ)) := by
  intro τ F hF
  let F0 := occupation_borelComap (fun v => r.1⁻¹ • v)
    (continuous_const_smul r.1⁻¹).measurable F
  obtain ⟨V, hV, hVQ, huniq⟩ := hQ (σ₀ + r.1 ^ 2 * τ) F0
    (occupation_scalarDatum_inverse σ₀ τ r F hF)
  have hVt := occupation_scalarTerminal_pullback σ₀ τ r B F0 V hV
  rw [occupation_scalarDatum_cancel] at hVt
  refine ⟨V ∘ parabolicAffine σ₀ 0 r.1, hVt, ?_, ?_⟩
  · intro σ hστ y
    let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
    have hf : terminalPositionDatum (τ := σ₀ + r.1 ^ 2 * τ) F0 =
        occupation_borelComap (occupation_positionEquiv Φ τ).symm
          (occupation_positionEquiv Φ τ).symm.measurable (terminalPositionDatum F) := by
      ext x
      change F (r.1⁻¹ • x.1) = F (Φ.positionInv x.1)
      simp only [Φ, KineticAffineScaling.positionInv, KineticAffineScaling.ofRadius, sub_zero]
    have hh := hVQ (Φ.time σ) (Φ.time_le_iff.mpr hστ) (occupation_positionEquiv Φ σ y)
    rw [hf] at hh
    exact hh
  · intro W hW q hq
    have hWi := occupation_scalarTerminal_inverse σ₀ τ r B F W hW
    have heq := huniq (W ∘ parabolicAffine (-σ₀ / r.1 ^ 2) 0 r.1⁻¹) hWi
      (show parabolicAffine σ₀ 0 r.1 q ∈
        ParabolicProbe.scalarPastClosedCylinder (wholeSpace d) (fun _ => 0)
          (σ₀ + r.1 ^ 2 * τ) from by
        rw [pastClosed_wholeSpace] at hq ⊢
        change σ₀ + r.1 ^ 2 * q.1 ≤ σ₀ + r.1 ^ 2 * τ
        linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg r.1)])
    simpa only [Function.comp_apply, occupation_inverse_forward] using heq
end

end

section
open Scaling MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
/-- The given parabolic marginal bundle transports directly to the constructed scaled kernel. -/
theorem occupation_scaled_marginalBundle {d : ℕ} (σ₀ : ℝ)
    (r : {r : ℝ // 0 < r}) {B : CoefficientField d}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient B) K) :
    HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
      MeasurableSet.univ (zIndependentCoefficient (scaledCoefficient B σ₀ 0 r))
      (KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace
        (KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r)) K) := by
  intro _hBz
  obtain ⟨Q, -, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ := hP (fun _ _ _ _ => rfl)
  let Φ := KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
  let Kt := KineticAffineScaling.pushKernel (KineticAffineScaling.mapsDomain_wholeSpace Φ) K
  refine ⟨occupation_pushParabolicFamily Φ Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ hστ y z
    apply (wholeSpacePositionEquiv d τ).measurableEmbedding.map_injective
    have ha := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal Kt
      MeasurableSet.univ σ τ hστ (positionStateZero (wholeSpace d) (fun _ => 0) σ y)
    have hb := MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal Kt
      MeasurableSet.univ σ τ hστ (evolutionStateOfPosition (wholeSpace d) (fun _ => 0) σ y z)
    have hi := occupation_scaled_firstMarginal_independent Φ K hP σ τ hστ y.1 0 z
    exact ha.trans (hi.trans hb.symm)
  · exact occupation_pushParabolicFamily_endpoint Φ Q h2
  · exact occupation_pushParabolicFamily_positive Φ Q h3
  · exact occupation_pushParabolicFamily_contraction Φ Q h4
  · exact occupation_pushParabolicFamily_composition Φ Q h5
  · intro σ τ hστ y f
    let eσ := occupation_positionEquiv Φ σ
    let eτ := occupation_positionEquiv Φ τ
    let f0 := occupation_borelComap eτ.symm eτ.symm.measurable f
    have heval := h6 (Φ.time σ) (Φ.time τ) (Φ.time_le_iff.mpr hστ) (eσ y) f0
    have hc := occupation_parabolicMarginal_conjugate Φ K hP σ τ hστ y
    have hi := congrArg (fun μ => ∫ x, f x ∂μ) hc
    have hm := eτ.symm.measurableEmbedding.integral_map (fun x => f x)
      (μ := parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time τ)
        (Φ.time_le_iff.mpr hστ) (eσ y))
    exact heval.trans (hi.trans hm).symm
  · exact occupation_parabolicMarginal_measurable Kt
  · intro σ
    have hc := occupation_parabolicKernel_conjugate Φ K hP σ σ le_rfl
    have hident := congrArg (kernelConj (occupation_positionEquiv Φ σ)
      (occupation_positionEquiv Φ σ)) (h8 (Φ.time σ))
    exact hc.trans (hident.trans (kernelConj_id (occupation_positionEquiv Φ σ)))
  · intro σ s τ hσs hsτ
    have hc := occupation_parabolicKernel_conjugate Φ K hP σ τ (hσs.trans hsτ)
    have hcs := occupation_parabolicKernel_conjugate Φ K hP σ s hσs
    have hct := occupation_parabolicKernel_conjugate Φ K hP s τ hsτ
    have hold := congrArg (kernelConj (occupation_positionEquiv Φ σ)
      (occupation_positionEquiv Φ τ))
      (h9 (Φ.time σ) (Φ.time s) (Φ.time τ)
        (Φ.time_le_iff.mpr hσs) (Φ.time_le_iff.mpr hsτ))
    have hcomp := kernelConj_comp (occupation_positionEquiv Φ σ)
      (occupation_positionEquiv Φ s) (occupation_positionEquiv Φ τ)
      (parabolicMarginalKernel K MeasurableSet.univ (Φ.time σ) (Φ.time s)
        (Φ.time_le_iff.mpr hσs))
      (parabolicMarginalKernel K MeasurableSet.univ (Φ.time s) (Φ.time τ)
        (Φ.time_le_iff.mpr hsτ))
    exact hc.trans (hold.trans (hcomp.trans
      (congrArg₂ (fun A B => A ∘ₖ B) hct.symm hcs.symm)))
  · exact occupation_scalarTerminalClause_scale σ₀ r B Q h10
end

section
open HypoellipticAleksandrov.Parabolic MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- The unit-time duality conclusion supplies all slab densities by the source scaling. -/
theorem occupation_scaling_of_duality
    (lam Lam : ℝ)
    (hDuality :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ],
        ∃ g : TimeVelocity d → ℝ, IsOccupationDensity K 0 1 ρ g ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)) ∧
            occupationLpNorm 1 γ g ≤ C γ * (ρ univ).toReal ) :
    ∃ C : ℝ → ℝ,
      (∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d → 0 ≤ C γ) ∧
      ∀ (B : CoefficientField d) (_hB : IsSectionTwoCoefficient lam Lam B)
        (S : WholeFamily d) (K : WholeKernel d)
        (_hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) (identityDrift d) S K)
        (_hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => (0 : Vec d))
          MeasurableSet.univ (zIndependentCoefficient B) K)
        (ρ : Measure (Vec d)) [IsFiniteMeasure ρ]
        (σ₀ T : ℝ) (hT : 0 < T),
        let r : {r : ℝ // 0 < r} := ⟨sqrt T, sqrt_pos.2 hT⟩
        let Φ := Scaling.KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
        let Ktilde := Scaling.KineticAffineScaling.pushKernel
          (Scaling.KineticAffineScaling.mapsDomain_wholeSpace Φ) K
        let ρtilde := ρ.map (fun v => (sqrt T)⁻¹ • v)
        ∃ (g gtilde : TimeVelocity d → ℝ),
          IsOccupationDensity K σ₀ T ρ g ∧
          IsOccupationDensity Ktilde 0 1 ρtilde gtilde ∧
          (∀ q, g q = T ^ (-(d : ℝ) / 2) *
            gtilde (q.1 / T, (sqrt T)⁻¹ • q.2)) ∧
          ∀ γ, 1 ≤ γ → γ ≤ ((d : ℝ) + 1) / d →
            MemLp g (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) ∧
            MemLp gtilde (ENNReal.ofReal γ)
              (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)) ∧
            occupationLpNorm T γ g =
              T ^ occupationBeta d γ * occupationLpNorm 1 γ gtilde ∧
            occupationLpNorm T γ g ≤
              C γ * (ρ univ).toReal * T ^ occupationBeta d γ := by
  obtain ⟨C, hC0, hunit⟩ := hDuality
  refine ⟨C, hC0, ?_⟩
  intro B hB S K hreal hP ρ _ σ₀ T hT
  dsimp only
  let r : {r : ℝ // 0 < r} := ⟨sqrt T, sqrt_pos.mpr hT⟩
  let Φ := Scaling.KineticAffineScaling.ofRadius σ₀ 0 0 (identityDrift d) r
  let Kt := Scaling.KineticAffineScaling.pushKernel
    (Scaling.KineticAffineScaling.mapsDomain_wholeSpace Φ) K
  let ρt := ρ.map (fun v => (sqrt T)⁻¹ • v)
  have hBt := scaledCoefficient_sectionTwo lam Lam B hB σ₀ 0 r
  have hr := Scaling.realizes_ofRadius_wholeSpace σ₀ 0 0 r hreal
  have hPt := occupation_scaled_marginalBundle σ₀ r K hP
  obtain ⟨gt, hgt, hnorm⟩ := hunit (scaledCoefficient B σ₀ 0 r) hBt
    (Scaling.fiberOperator Kt MeasurableSet.univ) Kt hr hPt ρt
  let g := fun q => T ^ (-(d : ℝ) / 2) *
    gt (parabolicAffine 0 0 (sqrt T)⁻¹ q)
  have hg := isOccupationDensity_scaled K σ₀ hT ρ gt hgt
  have hgeq : ∀ q, g q = T ^ (-(d : ℝ) / 2) *
      gt (q.1 / T, (sqrt T)⁻¹ • q.2) := by
    intro q
    dsimp [g]
    congr 2
    apply Prod.ext
    · change 0 + (sqrt T)⁻¹ ^ 2 * q.1 = q.1 / T
      rw [inv_pow, sq_sqrt hT.le]
      simp only [zero_add, inv_mul_eq_div]
    · simp only [parabolicAffine, zero_add]
  refine ⟨g, gt, hg, hgt, hgeq, ?_⟩
  intro γ hγ0 hγ1
  obtain ⟨hmem, hbd⟩ := hnorm γ hγ0 hγ1
  have hmemg : MemLp g (ENNReal.ofReal γ)
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) := by
    apply occupation_memLp_pullback 0 0 (inv_pos.mpr (sqrt_pos.mpr hT))
    simpa only [occupation_inverseScaling_image_slab hT] using hmem
  have hnormeq : occupationLpNorm T γ g =
      T ^ occupationBeta d γ * occupationLpNorm 1 γ gt := by
    rw [show g = fun q => T ^ (-(d : ℝ) / 2) *
      gt (q.1 / T, (sqrt T)⁻¹ • q.2) from funext hgeq]
    exact occupationLpNorm_scaledDensity hT (zero_le_one.trans hγ0) gt
  have hmass : (ρt univ).toReal = (ρ univ).toReal := by
    have hm : Measurable (fun v : Vec d => (sqrt T)⁻¹ • v) :=
      (continuous_const_smul (sqrt T)⁻¹).measurable
    change (ρ.map (fun v => (sqrt T)⁻¹ • v) univ).toReal = _
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  refine ⟨hmemg, hmem, hnormeq, ?_⟩
  rw [hnormeq]
  rw [hmass] at hbd
  have hh := mul_le_mul_of_nonneg_left hbd
    (rpow_nonneg hT.le (occupationBeta d γ))
  calc
    _ ≤ T ^ occupationBeta d γ * (C γ * (ρ univ).toReal) := hh
    _ = _ := by ring
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
