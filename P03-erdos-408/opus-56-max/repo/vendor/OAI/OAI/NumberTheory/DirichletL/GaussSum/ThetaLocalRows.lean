module

public import OAI.NumberTheory.DirichletL.GaussSum.AbelPhaseLimit

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Complex ActualEisensteinCubic ShortDraftLatticeCount

open scoped Topology

namespace ActualEisensteinCubic

section

open EisensteinEmbedding ConcreteTraceCRT

theorem actual_fixed_kernel_eq_dualFixedTerm
    (a b k l) (η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let y : O := dualFrequencyEquiv (k,l)
    Complex.exp (- Real.pi *
        OscSpecial.dualScale η a b *
        ‖eisEmbedding y‖ ^ 2) *
      fixedDualPhase c y =
      OscSpecial.dualFixedTerm η a b (k,l) := by
  let c : O := ActualEisensteinCoordinates.eval a b
  let y : O := dualFrequencyEquiv (k,l)
  dsimp only
  rw [show Complex.exp (-Real.pi * OscSpecial.dualScale η a b * ‖eisEmbedding y‖ ^ 2) = OscSpecial.dualAmp η a b (k,l) by
      rw [show ‖eisEmbedding y‖ ^2 = (k^2+k*l+l^2 : ℂ) by exact_mod_cast dualFrequencyEquiv_norm_sq k l]
      dsimp [OscSpecial.dualAmp, OscSpecial.dualScale, OscSpecial.dualQ]
      simp, show fixedDualPhase c y = Complex.exp (Complex.I * OscSpecial.phaseAngle a b (k,l)) by
      rw [show fixedDualPhase c y = Complex.exp (-(2 * Real.pi * Complex.I * ((a-b)*k^2+2*a*k*l+b*l^2)) / 4) by
          change ShortDraftTrace.breveE
            (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
              ActualEisensteinCoordinates.eval (k+l) k ^2)) /
              eisLam / 4) = _
          simpa using breveE_dual_quadratic_real_scale 1 a b k l]
      congr 1
      dsimp [OscSpecial.phaseAngle, OscSpecial.dualTrace]
      push_cast
      ring]
  rfl

section
variable (a b : ℤ) (η : ℝ) (y : O)

noncomputable def actualVariableDualKernel  :=
  Complex.exp (- Real.pi *
    OscSpecial.dualScale η a b *
    ‖eisEmbedding y‖ ^ 2) *
  ShortDraftTrace.breveE
    (eisEmbedding (-(ActualEisensteinCoordinates.eval a b * y^2)) /
      eisLam /
      (4 * OscSpecial.r η a b : ℝ))

noncomputable def actualFixedDualKernel  :=
  Complex.exp (- Real.pi *
    OscSpecial.dualScale η a b *
    ‖eisEmbedding y‖ ^ 2) *
  fixedDualPhase (ActualEisensteinCoordinates.eval a b) y

end

private theorem dualScale_cast (η a b) :
    OscSpecial.dualScale η a b =
      η * OscSpecial.q a b /
        (4 * (OscSpecial.r η a b : ℂ)) := by
  dsimp [OscSpecial.dualScale]
  push_cast
  ring

end

section

open EisensteinEmbedding ConcreteTraceCRT

theorem actualFixedAbelLimit (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    letI : Finite (O ⧸ Ideal.span {(2 : O)}) :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
    let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := (((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2)
    Tendsto (fun η : ℝ => (η : ℂ) *
      ∑' y : O, actualFixedDualKernel a b η y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (K * ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r))) := by
  simpa only [actualFixedDualKernel, mul_comm] using
    variableDualPhase_abel_limit a b hc

end

section

open EisensteinEmbedding ConcreteTraceCRT

theorem actual_oscillatory_poisson_kernel
    (a b) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    ∑' z : O,
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (- Real.pi * η *
        ‖eisEmbedding z‖ ^ 2) =
      1 / OscSpecial.R η a b ^ (1 / 2 : ℂ) *
        ∑' y : O, actualVariableDualKernel a b η y := by
  dsimp only
  rw [actual_oscillatory_poisson a b hc η hη]
  congr 1
  apply tsum_congr
  intro y
  unfold actualVariableDualKernel
  rw [dualScale_cast]

end

section

open EisensteinEmbedding ConcreteTraceCRT

theorem actualVariableAbelLimit (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    letI : Finite (O ⧸ Ideal.span {(2 : O)}) :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
    let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := (((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2)
    Tendsto (fun η : ℝ => (η : ℂ) *
      (1 / (OscSpecial.R η (a : ℝ) (b : ℝ) : ℂ) ^ (1/2 : ℂ) *
        ∑' y : O, actualVariableDualKernel a b η y))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt (OscSpecial.q (a : ℝ) (b : ℝ)) / 2 : ℝ) : ℂ) *
        (K * ∑ r : O ⧸ Ideal.span {(2 : O)},
          fixedDualPhase c (GaussianShiftedPartition.representative 2 r)))) := by
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  exact abel_transfer
    (fun η => 1 / (OscSpecial.R η a b : ℂ) ^ (1/2))
    (fun η => ∑' y : O, actualVariableDualKernel a b η y)
    (fun η => ∑' y : O, actualFixedDualKernel a b η y)
    _ _ (OscSpecial.prefactor_tendsto (by
        change 0 < (a : ℝ)^2 - a*b+b^2
        exact_mod_cast by
          linarith))
    (actualFixedAbelLimit a b hc)
    (by
        have hqZ := coordinate_norm_pos_of_nonzero a b hc
        apply (OscSpecial.normalized_dual_phase_sum_error_tendsto_zero (by
                change 0 < (a : ℝ)^2 - a*b+b^2
                exact_mod_cast by
                  linarith)).congr'
        filter_upwards [self_mem_nhdsWithin] with η hη
        change 0 < η at hη
        have hvar :
            ∑' y : O, actualVariableDualKernel a b η y =
              ∑' z : ℤ × ℤ, OscSpecial.dualVarTerm η a b z := by
          calc
            _ =
                _ :=
              (dualFrequencyEquiv.tsum_eq (actualVariableDualKernel a b η)).symm
            _ = _ := by
              apply tsum_congr
              intro z
              have hqZ := coordinate_norm_pos_of_nonzero a b hc
              have h := (dual_gaussian_is_actual_trace_phase
                a b z.1 z.2 hc η hη).symm.trans
                  (OscSpecial.dualGaussian_eq_dualVarTerm hη (by
                      change 0 < (a : ℝ)^2 - a*b+b^2
                      exact_mod_cast by
                        linarith) z)
              unfold actualVariableDualKernel
              rwa [dualScale_cast]
        have hfixed :
            ∑' y : O, actualFixedDualKernel a b η y =
              ∑' z : ℤ × ℤ, OscSpecial.dualFixedTerm η a b z := by
          calc
            _ =
                _ :=
              (dualFrequencyEquiv.tsum_eq (actualFixedDualKernel a b η)).symm
            _ = _ := by
              apply tsum_congr
              intro z
              rcases z with ⟨k,l⟩
              exact actual_fixed_kernel_eq_dualFixedTerm a b k l η
        grind)

end

section

section
variable (a b : ℤ)

theorem dual_abel_coefficient
    (hq : 0 < OscSpecial.q a b) :
    let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
    let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
    (4 / OscSpecial.q a b : ℝ) *
      (2 / (Real.sqrt 3 *
        (a2*a2-a2*b2+b2*b2 : ℤ)) : ℝ) =
      ((2 / (Real.sqrt 3 * OscSpecial.q a b) : ℝ) : ℂ) := by
  dsimp only
  rw [two_coordinate_norm_four]
  push_cast
  ring

theorem full_dual_abel_coefficient
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let q : ℝ := OscSpecial.q a b
    let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
    let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
    (Real.sqrt q / 2 : ℝ) *
      ((4 / q : ℝ) *
        (2 / (Real.sqrt 3 *
          (a2*a2-a2*b2+b2*b2 : ℤ)) : ℝ)) =
      ((2 / (Real.sqrt 3 * ‖ConcreteTraceCRT.eisEmbedding c‖) : ℝ) : ℂ) / 2 := by
  dsimp only
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  rw [dual_abel_coefficient a b (by
      change 0 < (a : ℝ)^2 - a*b+b^2
      exact_mod_cast by linarith)]
  have hqnorm := show OscSpecial.q (a : ℝ) (b : ℝ) = ‖OAI.ConcreteTraceCRT.eisEmbedding (ActualEisensteinCoordinates.eval a b)‖ ^ 2 by
      rw [eisEmbedding_eval_norm_sq]
      dsimp [OscSpecial.q]
      push_cast
      ring
  rw [show Real.sqrt (OscSpecial.q a b) = ‖ConcreteTraceCRT.eisEmbedding (ActualEisensteinCoordinates.eval a b)‖ by rw [hqnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)], hqnorm]
  push_cast
  grind

end

open EisensteinEmbedding ConcreteTraceCRT

theorem quadraticGammaO_eq_fourTerms (a b)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    quadraticGammaO (ActualEisensteinCoordinates.eval a b) hc =
      breveGaussianFourTerms a b := by
  let c : O := ActualEisensteinCoordinates.eval a b
  let n : ℝ := ‖eisEmbedding c‖
  let q : ℝ := OscSpecial.q a b
  let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
  let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
  let L2 : ℂ := (2 / (Real.sqrt 3 *
    (a2*a2-a2*b2+b2*b2)) : ℝ)
  let : Finite (O ⧸ Ideal.span {(2 : O)}) :=
    finite_quotient_span (by norm_num : (2 : O) ≠ 0)
  let : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
  let S : ℂ := ∑ r : O ⧸ Ideal.span {(2 : O)},
    fixedDualPhase c (GaussianShiftedPartition.representative 2 r)
  have hEq0 := tendsto_nhds_unique
    (original_abel_gamma_limit c hc)
    (by
        apply (actualVariableAbelLimit a b hc).congr'
        filter_upwards [self_mem_nhdsWithin] with η hη
        rw [actual_oscillatory_poisson_kernel a b hc η hη])
  have hC : (Real.sqrt q / 2 : ℝ) *
      ((4 / q : ℝ) * L2) =
      (2 / (Real.sqrt 3 * n) : ℝ) / 2 := by
    grind [full_dual_abel_coefficient]
  have hA : ((2 / (Real.sqrt 3 * n) : ℝ) : ℂ) ≠ 0 := by
    have hn : 0 < n := norm_pos_iff.mpr (eisEmbedding_ne_zero hc)
    have hs : 0 < Real.sqrt 3 := by positivity
    exact_mod_cast ne_of_gt (div_pos (by norm_num : (0 : ℝ) < 2)
      (mul_pos hs hn))
  have hG : quadraticGammaO c hc = S / 2 := by
    grind
  change quadraticGammaO c hc = breveGaussianFourTerms a b
  calc
    _ = _ := hG
    _ = _ := fixedDualPhase_four_terms a b

end

end ActualEisensteinCubic

theorem theta_counter_lambda_eq : ActualEisensteinCubic.lambda =
    ActualEisensteinCoordinates.eval (-1) 1 := by
  rw [ActualEisensteinCubic.lambda, ActualEisensteinCoordinates.eval, show ActualEisensteinCubic.omega = ActualEisensteinCoordinates.omega by rfl]
  ring
