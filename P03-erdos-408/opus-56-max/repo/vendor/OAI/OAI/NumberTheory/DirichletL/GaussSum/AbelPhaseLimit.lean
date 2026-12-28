module

public import OAI.NumberTheory.DirichletL.PrimeRows.RationalApproximation

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Complex ActualEisensteinCubic ShortDraftLatticeCount

open scoped Topology

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

private theorem sum_zmod_two_square (f : ZMod 2 × ZMod 2 → ℂ) :
    ∑ p : ZMod 2 × ZMod 2, f p =
      f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  rw [Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := rfl
  grind

theorem fixedDualPhase_quotient_two_four_residues (c) :
    letI : Finite (O ⧸ Ideal.span {(2 : O)}) :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
    ∑ r : O ⧸ Ideal.span {(2 : O)},
      fixedDualPhase c (GaussianShiftedPartition.representative 2 r) =
      fixedDualPhase c (ActualEisensteinCoordinates.eval 0 0) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 0 1) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 1 0) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 1 1) := by
  let h2 : (2 : O) ≠ 0 := by norm_num
  let : Finite (O ⧸ Ideal.span {(2 : O)}) := finite_quotient_span h2
  let : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
  let e := rationalCoordEquiv 2 (by norm_num)
  let P : O ⧸ Ideal.span {(2 : O)} → ℂ :=
    fun r => fixedDualPhase c (GaussianShiftedPartition.representative 2 r)
  have hpoint (p : ZMod 2 × ZMod 2) :
      P (e p) = fixedDualPhase c
        (ActualEisensteinCoordinates.eval (ZMod.cast p.1) (ZMod.cast p.2)) := by
    dsimp only [P]
    apply fixedDualPhase_eq_of_mod_two
    rw [GaussianShiftedPartition.representative_spec]
    exact rfl
  rw [show ∑ r : O ⧸ Ideal.span {(2 : O)},
      fixedDualPhase c (GaussianShiftedPartition.representative 2 r) =
      ∑ r : O ⧸ Ideal.span {(2 : O)}, P r from rfl, show ∑ r : O ⧸ Ideal.span {(2 : O)}, P r = ∑ p : ZMod 2 × ZMod 2, fixedDualPhase c (ActualEisensteinCoordinates.eval (ZMod.cast p.1) (ZMod.cast p.2)) by
          calc
            _ =
                _ := (e.sum_comp P).symm
            _ = _ := by
              grind, sum_zmod_two_square]
  simp only [ZMod.cast_zero, show (ZMod.cast (1 : ZMod 2) : ℤ) = 1 by decide]

theorem fixedDualPhase_coordinates (a b x y) :
    fixedDualPhase (ActualEisensteinCoordinates.eval a b)
      (ActualEisensteinCoordinates.eval x y) =
      ShortDraftTrace.breveE
        (-((a + b *omega3) *
          (x + y *omega3)^2) / eisLam / 4) := by
  unfold fixedDualPhase
  rw [map_neg, map_mul, map_pow, eisEmbedding_eval, eisEmbedding_eval]

theorem fixedDualPhase_four_terms (a b : ℤ) :
    letI : Finite (O ⧸ Ideal.span {(2 : O)}) :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
    (∑ r : O ⧸ Ideal.span {(2 : O)},
      fixedDualPhase (ActualEisensteinCoordinates.eval a b)
        (GaussianShiftedPartition.representative 2 r)) / 2 =
      breveGaussianFourTerms a b := by
  let : Finite (O ⧸ Ideal.span {(2 : O)}) :=
    finite_quotient_span (by norm_num : (2 : O) ≠ 0)
  let : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
  rw [fixedDualPhase_quotient_two_four_residues, fixedDualPhase_coordinates a b 0 0,
    fixedDualPhase_coordinates a b 0 1,
    fixedDualPhase_coordinates a b 1 0,
    fixedDualPhase_coordinates a b 1 1]
  unfold breveGaussianFourTerms
  norm_num
  ring_nf

end ActualEisensteinCubic

namespace OscSpecial

noncomputable def dualQ (z : ℤ × ℤ)  :=
  z.1 ^ 2 + z.1 * z.2 + (z.2 : ℝ) ^ 2

section
variable (a b : ℝ)

noncomputable def dualTrace (z : ℤ × ℤ)  :=
  (a - b) * z.1 ^ 2 + 2 * a * z.1 * z.2 +
    b * z.2 ^ 2

noncomputable def phaseA  := 3 * q a b / 16

noncomputable def phaseAngle (z)  :=
  -(Real.pi / 2) * dualTrace a b z

end

section
variable (η a b : ℝ) (z : ℤ × ℤ)

noncomputable def dualAmp  :=
  Real.exp (-Real.pi * (η * q a b / (4 * r η a b)) * dualQ z)

noncomputable def dualVarTerm  :=
  dualAmp η a b z *
    Complex.exp (Complex.I * (phaseAngle a b z / r η a b : ℝ))

noncomputable def dualFixedTerm  :=
  dualAmp η a b z *
    Complex.exp (Complex.I * phaseAngle a b z)

end

private theorem dualQ_nonneg (z) : 0 ≤ dualQ z := by
  unfold dualQ
  nlinarith

private theorem phaseA_nonneg {a b } (hq : 0 ≤ q a b) :
    0 ≤ phaseA a b := by
  unfold phaseA
  positivity

noncomputable def dualRealGauss (t) (z)  :=
  Real.exp (-Real.pi * t * dualQ z)

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem dualRealGauss_summable :
    Summable (dualRealGauss t) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have hE : Summable (fun z : ℤ × ℤ =>
      RankTwoPoisson.eisGauss t (z.1,-z.2)) :=
    (e.summable_iff).2 (RankTwoPoisson.eis_gauss_summable ht)
  convert hE.norm using 1
  funext z
  dsimp [dualRealGauss, RankTwoPoisson.eisGauss]
  rw [Complex.norm_exp]
  simp only [Complex.ofReal_re]
  congr 1
  dsimp [dualQ, RankTwoPoisson.eisQ]
  push_cast
  ring

private theorem dualMoment_summable :
    Summable (fun z => dualQ z * dualRealGauss t z) := by
  have hmaj : Summable (fun z =>
      2 / (Real.pi * t) * dualRealGauss (t / 2) z) :=
    (dualRealGauss_summable (half_pos ht)).mul_left _
  apply hmaj.of_nonneg_of_le
  · intro z
    exact mul_nonneg (dualQ_nonneg z) (Real.exp_pos _).le
  · intro z
    convert GaussianMoment.gaussian_moment_term_bound
          (dualQ z) (Real.pi * t) (dualQ_nonneg z) (mul_pos Real.pi_pos ht) using 1 <;> dsimp [dualRealGauss] <;> ring_nf

end

private theorem dualAmp_summable {η a b } (hη : 0 < η) (hq : 0 < q a b) :
    Summable (dualAmp η a b) := by
  have hr : 0 < r η a b := r_pos hη hq
  convert dualRealGauss_summable (show 0 < η * q a b / (4 * r η a b) by positivity) using 1
  funext z
  exact rfl

noncomputable def phaseErrorConstant (a b)  :=
  Real.pi / 2 * phaseBoundConstant a b * phaseA a b

theorem normalized_dual_phase_sum_error {η a b }
    (hη : 0 < η) (hq : 0 < q a b) (hrle : r η a b ≤ 2) :
    η * ‖ ∑' z : ℤ × ℤ, dualVarTerm η a b z -
      (∑' z : ℤ × ℤ, dualFixedTerm η a b z)‖ ≤
      phaseErrorConstant a b * η ^ 3 *
        ∑' z : ℤ × ℤ,
          dualQ z * dualRealGauss (η * q a b / 8) z := by
  let t : ℝ := η * q a b / 8
  have ht : 0 < t := by positivity
  have hK : 0 ≤ phaseErrorConstant a b := by
      unfold phaseErrorConstant
      exact mul_nonneg (mul_nonneg (half_pos Real.pi_pos).le
        (phaseBoundConstant_pos a b).le) (phaseA_nonneg hq.le)
  have hpoint (z : ℤ × ℤ) :
      ‖dualVarTerm η a b z - dualFixedTerm η a b z‖ ≤
        phaseErrorConstant a b * η ^ 2 *
          (dualQ z * dualRealGauss t z) := by
    have hbase := show ‖dualVarTerm η a b z - dualFixedTerm η a b z‖ ≤ dualAmp η a b z * (Real.pi / 2 * phaseBoundConstant a b * dualQ z) * (phaseA a b * η ^ 2) by
        have hA := phaseA_nonneg hq.le
        have hamp : 0 ≤ dualAmp η a b z := (Real.exp_pos _).le
        have hphase := GaussianPhasePointwise.exp_imag_denominator_error
          (phaseAngle a b z) (phaseA a b) η hA
        rw [← show r η a b = 1 + phaseA a b * η ^ 2 by
            unfold r phaseA
            ring] at hphase
        have hangle := show |phaseAngle a b z| ≤ Real.pi / 2 * phaseBoundConstant a b * dualQ z by
            dsimp [phaseAngle, dualTrace, dualQ]
            rw [abs_mul, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left (quadratic_phase_abs_le a b (z.1 : ℝ) (z.2 : ℝ)) (half_pos Real.pi_pos).le
        dsimp [dualVarTerm, dualFixedTerm]
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp]
        nlinarith [mul_le_mul_of_nonneg_right hangle (mul_nonneg hA (sq_nonneg η))]
    have hamp := show dualAmp η a b z ≤ dualRealGauss (η * q a b / 8) z by
        have hr : 0 < r η a b := r_pos hη hq
        have hp : 0 < η * q a b := mul_pos hη hq
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right (show η * q a b / 8 ≤ η * q a b / (4 * r η a b) by
            apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8)
              (by positivity : 0 < 4 * r η a b)).2
            nlinarith)
          (mul_nonneg Real.pi_pos.le (dualQ_nonneg z))
        nlinarith
    have hmul := mul_le_mul_of_nonneg_right hamp (mul_nonneg
        (mul_nonneg (mul_nonneg (half_pos Real.pi_pos).le
          (phaseBoundConstant_pos a b).le) (dualQ_nonneg z))
        (mul_nonneg (phaseA_nonneg hq.le) (sq_nonneg η)))
    dsimp [t, phaseErrorConstant]
    grind
  have hmajor : Summable (fun z =>
      phaseErrorConstant a b * η ^ 2 *
        (dualQ z * dualRealGauss t z)) :=
    (dualMoment_summable ht).mul_left _
  have hnorm := hmajor.of_nonneg_of_le (fun z => norm_nonneg _) hpoint
  calc
    _ =
      _ := by
        rw [((dualAmp_summable hη hq).of_norm_bounded
            (fun z => le_of_eq (by
                dsimp [dualVarTerm]
                rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
                exact abs_of_nonneg (Real.exp_pos _).le))).tsum_sub ((dualAmp_summable hη hq).of_norm_bounded
            (fun z => le_of_eq (by
                dsimp [dualFixedTerm]
                rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
                exact abs_of_nonneg (Real.exp_pos _).le)))]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) hη.le
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hpoint hnorm hmajor) hη.le
    _ = _ := by
      rw [tsum_mul_left]
      ring

private theorem dual_moment_reindex (t) :
    ∑' z : ℤ × ℤ, dualQ z * dualRealGauss t z =
      ∑' z : ℤ × ℤ,
        RankTwoPoisson.eisQ z * GaussianMoment.realGauss t z := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  calc
    _ =
        ∑' z : ℤ × ℤ,
          RankTwoPoisson.eisQ (e z) * GaussianMoment.realGauss t (e z) := by
      apply tsum_congr
      intro z
      simp only [GaussianMoment.realGauss, dualRealGauss, show RankTwoPoisson.eisQ (e z) = dualQ z by
          rcases z with ⟨k,l⟩
          change (k : ℝ) ^ 2 - k * (-l : ℤ) +
            (-l : ℤ) ^ 2 =
            k ^ 2 + k * l + l ^ 2
          push_cast
          ring]
    _ = _ :=
      e.tsum_eq (fun z =>
        RankTwoPoisson.eisQ z * GaussianMoment.realGauss t z)

theorem normalized_dual_phase_sum_error_tendsto_zero {a b }
    (hq : 0 < q a b) :
    Tendsto
      (fun η =>
        η * ‖ ∑' z : ℤ × ℤ, dualVarTerm η a b z -
          (∑' z : ℤ × ℤ, dualFixedTerm η a b z)‖)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := q a b / 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := 0)) (show Tendsto (fun η => phaseErrorConstant a b * η ^ 3 * ∑' z : ℤ × ℤ, dualQ z * dualRealGauss (η * q a b / 8) z) (𝓝[>] 0) (𝓝 0) by
        convert (show Tendsto (fun η => η ^ 3 * ∑' z : ℤ × ℤ, dualQ z * dualRealGauss (η * q a b / 8) z) (𝓝[>] 0) (𝓝 0) by
            convert GaussianMoment.scaled_moment_vanishes_const K (by positivity) using 1
            funext η
            dsimp [K]
            rw [dual_moment_reindex]
            ring_nf).const_mul (phaseErrorConstant a b) using 1
        · funext η
          ring
        · simp)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact mul_nonneg hη.le (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, show ∀ᶠ η : ℝ in 𝓝[>] 0, r η a b ≤ 2 from (show Tendsto (fun η : ℝ => r η a b) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) by
            have hc : ContinuousAt (fun η : ℝ => r η a b) 0 := by
              unfold r
              fun_prop
            simpa [r] using hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds (by norm_num))] with η hη hbound
    exact normalized_dual_phase_sum_error hη hq hbound

theorem dualGaussian_eq_dualVarTerm {η a b }
    (hη : 0 < η) (hq : 0 < q a b) (z) :
    RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z =
      dualVarTerm η a b z := by
  rw [dualGaussian_explicit hη hq z, show (z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2 = (dualQ z : ℂ) by
      dsimp [dualQ]
      push_cast
      ring, show ((a-b : ℝ) : ℂ) * z.1 ^ 2 + 2 * a * z.1 * z.2 + b * z.2 ^ 2 = dualTrace a b z by
      dsimp [dualTrace]
      push_cast
      ring, show -Real.pi * (η * q a b / (4 * r η a b) * dualQ z + Complex.I / (2 * r η a b) * dualTrace a b z) = (-Real.pi * (η * q a b / (4 * r η a b)) * dualQ z : ℝ) + Complex.I * (phaseAngle a b z / r η a b : ℝ) by
      dsimp [phaseAngle]
      push_cast
      ring, Complex.exp_add, ← Complex.ofReal_exp]
  rfl

end OscSpecial

namespace ActualEisensteinCubic

open EisensteinEmbedding

theorem two_coordinate_norm_four :
    let a := (ActualEisensteinCoordinates.coords (2 : O)).1
    let b := (ActualEisensteinCoordinates.coords (2 : O)).2
    ((a*a-a*b+b*b : ℤ) : ℝ) = 4 := by
  rw [show 2 = ActualEisensteinCoordinates.eval 2 0 by simp [ActualEisensteinCoordinates.eval], ShortDraftLatticeCount.coords_eval]
  norm_num

end ActualEisensteinCubic

theorem abel_transfer (P V W : ℝ → ℂ) (p w)
    (hP : Tendsto P (𝓝[>] 0) (𝓝 p))
    (hW : Tendsto (fun η : ℝ => (η : ℂ) * W η) (𝓝[>] (0 : ℝ)) (𝓝 w))
    (hE : Tendsto (fun η => η * ‖V η - W η‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Tendsto (fun η : ℝ => (η : ℂ) * (P η * V η))
      (𝓝[>] (0 : ℝ)) (𝓝 (p * w)) := by
  convert hP.mul (show Tendsto (fun η : ℝ => η * V η) (𝓝[>] 0) (𝓝 w) by
      convert hW.add (by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact hE.congr' (show (fun η : ℝ => ‖(η : ℂ) * (V η - W η)‖) =ᶠ[𝓝[>] (0 : ℝ)] fun η => η * ‖V η - W η‖ by
              filter_upwards [self_mem_nhdsWithin] with η hη
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]).symm) using 1
      · ring
      · simp) using 1
  grind

namespace ActualEisensteinCubic

private theorem breveE_norm_one_all (z) :
    ‖ShortDraftTrace.breveE z‖ = 1 := by
  change ‖Complex.exp (2 * Real.pi * Complex.I * (z + star z))‖ = 1
  rw [Complex.norm_exp]
  simp

open EisensteinEmbedding ConcreteTraceCRT

theorem variableDualPhase_abel_limit (a b : ℤ)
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
      ∑' y : O, fixedDualPhase c y *
        Complex.exp (-(Real.pi : ℂ) *
          (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
          (‖eisEmbedding y‖ ^ 2 : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (K * ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r))) := by
  let h2 : (2 : O) ≠ 0 := by norm_num
  let : Finite (O ⧸ Ideal.span {(2 : O)}) := finite_quotient_span h2
  let : Fintype (O ⧸ Ideal.span {(2 : O)}) := Fintype.ofFinite _
  let c : O := ActualEisensteinCoordinates.eval a b
  let a2 := (ActualEisensteinCoordinates.coords (2 : O)).1
  let b2 := (ActualEisensteinCoordinates.coords (2 : O)).2
  let L2 : ℂ := ((2 / (Real.sqrt 3 *
    ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
  let K : ℂ := (((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2)
  let W (η : ℝ) (y : O) := Complex.exp
    (-(Real.pi : ℂ) *
      OscSpecial.dualScale η (a : ℝ) (b : ℝ) *
      ‖eisEmbedding y‖ ^ 2)
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  have hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ) := by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast by linarith
  have hfiber (r : O ⧸ Ideal.span {(2 : O)}) :
      Tendsto (fun η : ℝ => (η : ℂ) *
        ∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w))
        (𝓝[>] 0) (𝓝 K) := by
    let F : ℝ → ℂ := fun t => ∑' w : O,
      Complex.exp (-(Real.pi : ℂ) * t *
        ‖eisEmbedding (GaussianShiftedPartition.representative 2 r + 2*w)‖ ^ 2)
    have h := OscSpecial.abel_mass_dual_scale (a : ℝ) (b : ℝ) hq F L2 (by
        simpa only [F, L2, a2, b2] using
          actual_O_fiber_gaussian_mass (2 : O)
            (GaussianShiftedPartition.representative 2 r) h2)
    grind
  have hpoint (η : ℝ) (hη : 0 < η) :
      (η : ℂ) * ∑' y : O, fixedDualPhase c y * W η y =
      ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) *
        ((η : ℂ) * ∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w)) := by
    have hrpos : 0 < OscSpecial.r η (a : ℝ) (b : ℝ) := by
      unfold OscSpecial.r
      positivity
    have htpos : 0 < OscSpecial.dualScale η (a : ℝ) (b : ℝ) := by
      unfold OscSpecial.dualScale
      positivity
    have hpart := fixedDualPhase_weighted_partition c (W η) (by
        apply ((eis_gaussian_summable htpos).norm).of_norm_bounded
        intro y
        simp only [norm_mul]
        rw [show ‖fixedDualPhase c y‖ = 1 by
            unfold fixedDualPhase
            exact breveE_norm_one_all _, one_mul])
    rw [hpart, Finset.mul_sum]
    ring
  have hlim := (show Tendsto (fun η : ℝ => ∑ r : O ⧸ Ideal.span {(2 : O)}, fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * ((η : ℂ) * ∑' w : O, W η (GaussianShiftedPartition.representative 2 r + 2*w))) (𝓝[>] (0 : ℝ)) (𝓝 (∑ r : O ⧸ Ideal.span {(2 : O)}, fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * K)) by
      apply tendsto_finsetSum Finset.univ
      intro r hr
      exact (hfiber r).const_mul _).congr' (show (fun η : ℝ => (η : ℂ) * ∑' y : O, fixedDualPhase c y * W η y) =ᶠ[ 𝓝[>] (0 : ℝ)] fun η : ℝ => ∑ r : O ⧸ Ideal.span {(2 : O)}, fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * ((η : ℂ) * ∑' w : O, W η (GaussianShiftedPartition.representative 2 r + 2*w)) by
      filter_upwards [self_mem_nhdsWithin] with η hη
      grind).symm
  have hKsum :
      ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * K =
      K * ∑ r : O ⧸ Ideal.span {(2 : O)},
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) := by
    rw [← Finset.sum_mul, mul_comm]
  grind
