module

public import OAI.NumberTheory.DirichletL.PrimeRows.RationalApproximation

@[expose] public noncomputable section

namespace OAI
open Filter
open scoped Topology
open Complex
open scoped Classical
open ActualEisensteinCubic

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

private theorem sum_zmod_two_square (f : ZMod 2 × ZMod 2 → ℂ) :
    (∑ p : ZMod 2 × ZMod 2, f p) =
      f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  rw [Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := rfl
  simp [hu]
  ring

theorem fixedDualPhase_quotient_two_four_residues (c : O) :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    (∑ r : O ⧸ ⟮(2 : O)⟯,
      fixedDualPhase c (GaussianShiftedPartition.representative 2 r)) =
      fixedDualPhase c (ActualEisensteinCoordinates.eval 0 0) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 0 1) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 1 0) +
      fixedDualPhase c (ActualEisensteinCoordinates.eval 1 1) := by
  let h2 : (2 : O) ≠ 0 := by norm_num
  let := finite_quotient_span h2
  let : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
  let e := rationalCoordEquiv 2 <| by norm_num
  let P :=
    fun r => fixedDualPhase c <| GaussianShiftedPartition.representative 2 r
  have hpoint (p : ZMod 2 × ZMod 2) :
      P (e p) = fixedDualPhase c
        (ActualEisensteinCoordinates.eval (ZMod.cast p.1) <| ZMod.cast p.2) := by
    dsimp only [P]
    apply fixedDualPhase_eq_of_mod_two
    rw [GaussianShiftedPartition.representative_spec]
    exact rationalCoordEquiv_apply 2 (by norm_num) p.1 p.2
  have hsum : (∑ r : O ⧸ ⟮(2 : O)⟯, P r) =
      ∑ p : ZMod 2 × ZMod 2,
        fixedDualPhase c
          (ActualEisensteinCoordinates.eval (ZMod.cast p.1) <| ZMod.cast p.2) := Eq.trans (e.sum_comp P).symm <| by
        grind
  rw [show (∑ r : O ⧸ ⟮(2 : O)⟯,
      fixedDualPhase c (GaussianShiftedPartition.representative 2 r)) =
      ∑ r : O ⧸ ⟮(2 : O)⟯, P r from rfl,
    hsum, sum_zmod_two_square]
  rfl

theorem fixedDualPhase_coordinates (a b x y : ℤ) :
    fixedDualPhase (ActualEisensteinCoordinates.eval a b)
      (ActualEisensteinCoordinates.eval x y) =
      ShortDraftTrace.breveE
        ((-(((a : ℂ)+(b : ℂ)*omega3) *
          ((x : ℂ)+(y : ℂ)*omega3)^2)) / eisLam / 4) := by
  unfold fixedDualPhase
  rw [map_neg, map_mul, map_pow, eisEmbedding_eval, eisEmbedding_eval]

theorem fixedDualPhase_four_terms (a b : ℤ) :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    (∑ r : O ⧸ ⟮(2 : O)⟯,
      fixedDualPhase (ActualEisensteinCoordinates.eval a b)
        (GaussianShiftedPartition.representative 2 r)) / 2 =
      breveGaussianFourTerms a b := by
  let :=
    finite_quotient_span (by norm_num : (2 : O) ≠ 0)
  rw [fixedDualPhase_quotient_two_four_residues,
    fixedDualPhase_coordinates a b 0 0,
    fixedDualPhase_coordinates a b 0 1,
    fixedDualPhase_coordinates a b 1 0,
    fixedDualPhase_coordinates a b 1 1]
  unfold breveGaussianFourTerms
  norm_num
  ring_nf

end ActualEisensteinCubic

namespace OscSpecial

noncomputable def dualQ (z : ℤ × ℤ) : ℝ :=
  (z.1 : ℝ) ^ 2 + (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2

section
variable (a b : ℝ)

noncomputable def dualTrace (z : ℤ × ℤ) : ℝ :=
  (a - b) * (z.1 : ℝ) ^ 2 + 2 * a * (z.1 : ℝ) * (z.2 : ℝ) +
    b * (z.2 : ℝ) ^ 2

noncomputable def phaseA : ℝ := 3 * q a b / 16

noncomputable def phaseAngle (z : ℤ × ℤ) : ℝ :=
  -(Real.pi / 2) * dualTrace a b z

end

section
variable (η a b : ℝ) (z : ℤ × ℤ)

noncomputable def dualAmp : ℝ :=
  Real.exp <| -Real.pi * (η * q a b / (4 * r η a b)) * dualQ z

noncomputable def dualVarTerm : ℂ :=
  (dualAmp η a b z : ℂ) *
    Complex.exp (Complex.I * ((phaseAngle a b z / r η a b : ℝ) : ℂ))

noncomputable def dualFixedTerm : ℂ :=
  (dualAmp η a b z : ℂ) *
    Complex.exp (Complex.I * (phaseAngle a b z : ℂ))

end

private theorem dualQ_nonneg (z : ℤ × ℤ) : 0 ≤ dualQ z := by
  unfold dualQ
  nlinarith [sq_nonneg ((z.1 : ℝ) + (z.2 : ℝ)), sq_nonneg (z.1 : ℝ),
    sq_nonneg (z.2 : ℝ)]

private theorem phaseAngle_bound (a b : ℝ) (z : ℤ × ℤ) :
    |phaseAngle a b z| ≤
      Real.pi / 2 * phaseBoundConstant a b * dualQ z := by
  have h := quadratic_phase_abs_le a b (z.1 : ℝ) (z.2 : ℝ)
  dsimp [phaseAngle, dualTrace, dualQ]
  rw [abs_mul, abs_neg, abs_of_pos <| half_pos Real.pi_pos]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left h (half_pos Real.pi_pos).le

private theorem r_eq_one_add_phaseA (η a b : ℝ) :
    r η a b = 1 + phaseA a b * η ^ 2 := by
  unfold r phaseA
  ring

private theorem phaseA_nonneg {a b : ℝ} (hq : 0 ≤ q a b) :
    0 ≤ phaseA a b := by
  unfold phaseA
  positivity

theorem dual_phase_term_error {η a b : ℝ} (_hη : 0 < η) (hq : 0 < q a b)
    (z : ℤ × ℤ) :
    ‖dualVarTerm η a b z - dualFixedTerm η a b z‖ ≤
      dualAmp η a b z *
        (Real.pi / 2 * phaseBoundConstant a b * dualQ z) *
        (phaseA a b * η ^ 2) := by
  have hA := phaseA_nonneg hq.le
  have hamp : 0 ≤ dualAmp η a b z := Real.exp_pos _ |>.le
  have hphase := GaussianPhasePointwise.exp_imag_denominator_error
    (phaseAngle a b z) (phaseA a b) η hA
  rw [← r_eq_one_add_phaseA η a b] at hphase
  have hangle' := mul_le_mul_of_nonneg_right (phaseAngle_bound a b z)
    <| mul_nonneg hA <| sq_nonneg η
  dsimp [dualVarTerm, dualFixedTerm]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp]
  nlinarith [mul_le_mul_of_nonneg_left hphase hamp,
    mul_le_mul_of_nonneg_left hangle' hamp]

noncomputable def dualRealGauss (t : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp <| -Real.pi * t * dualQ z

section
variable {t : ℝ} (ht : 0 < t)
include ht

private theorem dualRealGauss_summable :
    Summable <| dualRealGauss t := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.refl ℤ) <| Equiv.neg ℤ
  have hE : Summable fun z : ℤ × ℤ =>
      RankTwoPoisson.eisGauss t (z.1,-z.2) :=
    (e.summable_iff).2 <| RankTwoPoisson.eis_gauss_summable ht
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
    Summable fun z : ℤ × ℤ => dualQ z * dualRealGauss t z := by
  have hmaj : Summable (2 / (Real.pi * t) * dualRealGauss (t / 2) ·) :=
    dualRealGauss_summable (half_pos ht) |>.mul_left _
  apply hmaj.of_nonneg_of_le
  · intro z
    exact mul_nonneg (dualQ_nonneg z) (Real.exp_pos _).le
  · intro z
    convert (GaussianMoment.gaussian_moment_term_bound
      (dualQ z) (Real.pi * t) (dualQ_nonneg z) <| mul_pos Real.pi_pos ht) using 1 <;> dsimp [dualRealGauss] <;> ring_nf

end

section
variable (η a b : ℝ) (z : ℤ × ℤ)

private theorem dualAmp_eq_realGauss :
    dualAmp η a b z = dualRealGauss (η * q a b / (4 * r η a b)) z := rfl

private theorem dualAmp_norm_var :
    ‖dualVarTerm η a b z‖ = dualAmp η a b z := by
  dsimp [dualVarTerm]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
  exact abs_of_nonneg (Real.exp_pos _).le

private theorem dualAmp_norm_fixed :
    ‖dualFixedTerm η a b z‖ = dualAmp η a b z := by
  dsimp [dualFixedTerm]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
  exact abs_of_nonneg (Real.exp_pos _).le

end

section
variable {η a b : ℝ} (hη : 0 < η) (hq : 0 < q a b)
include hη hq

private theorem dualAmp_summable :
    Summable <| dualAmp η a b := by
  have hr := r_pos hη hq
  have ht : 0 < η * q a b / (4 * r η a b) := by positivity
  convert dualRealGauss_summable ht using 1
  funext z
  exact dualAmp_eq_realGauss η a b z

private theorem dualVar_summable :
    Summable <| dualVarTerm η a b :=
  dualAmp_summable hη hq |>.of_norm_bounded
    fun z => le_of_eq <| dualAmp_norm_var η a b z

private theorem dualFixed_summable :
    Summable <| dualFixedTerm η a b :=
  dualAmp_summable hη hq |>.of_norm_bounded
    fun z => le_of_eq <| dualAmp_norm_fixed η a b z

private theorem dualAmp_le_small (hrle : r η a b ≤ 2)
    (z : ℤ × ℤ) :
    dualAmp η a b z ≤ dualRealGauss (η * q a b / 8) z := by
  have hr := r_pos hη hq
  have ht : η * q a b / 8 ≤ η * q a b / (4 * r η a b) := by
    apply div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8)
      (by positivity : 0 < 4 * r η a b) |>.2
    nlinarith [mul_le_mul_of_nonneg_left hrle (mul_pos hη hq).le]
  apply Real.exp_le_exp.mpr
  nlinarith [(mul_le_mul_of_nonneg_right ht
    <| mul_nonneg Real.pi_pos.le <| dualQ_nonneg z)]

end

noncomputable def phaseErrorConstant (a b : ℝ) : ℝ :=
  Real.pi / 2 * phaseBoundConstant a b * phaseA a b

private theorem phaseErrorConstant_nonneg {a b : ℝ} (hq : 0 < q a b) :
    0 ≤ phaseErrorConstant a b := by
  exact mul_nonneg (mul_nonneg (half_pos Real.pi_pos).le
    (phaseBoundConstant_pos a b).le) <| phaseA_nonneg hq.le

theorem normalized_dual_phase_sum_error {η a b : ℝ}
    (hη : 0 < η) (hq : 0 < q a b) (hrle : r η a b ≤ 2) :
    η * ‖(∑' z : ℤ × ℤ, dualVarTerm η a b z) -
      (∑' z : ℤ × ℤ, dualFixedTerm η a b z)‖ ≤
      phaseErrorConstant a b * η ^ 3 *
        (∑' z : ℤ × ℤ,
          dualQ z * dualRealGauss (η * q a b / 8) z) := by
  let t := η * q a b / 8
  have ht : 0 < t := by dsimp [t]; positivity
  have hpoint (z : ℤ × ℤ) :
      ‖dualVarTerm η a b z - dualFixedTerm η a b z‖ ≤
        phaseErrorConstant a b * η ^ 2 *
          (dualQ z * dualRealGauss t z) := by
    have hbase := dual_phase_term_error hη hq z
    have hamp := dualAmp_le_small hη hq hrle z
    have hmul := mul_le_mul_of_nonneg_right hamp <| by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (half_pos Real.pi_pos).le
          (phaseBoundConstant_pos a b).le) <| dualQ_nonneg z)
        <| mul_nonneg (phaseA_nonneg hq.le) <| sq_nonneg η
    dsimp [t, phaseErrorConstant]
    calc
      _ ≤ dualRealGauss (η * q a b / 8) z *
          (Real.pi / 2 * phaseBoundConstant a b * dualQ z) *
          (phaseA a b * η ^ 2) :=
        le_trans hbase <| by nlinarith [hmul]
      _ = _ := by ring
  have hmajor : Summable fun z : ℤ × ℤ =>
      phaseErrorConstant a b * η ^ 2 *
        (dualQ z * dualRealGauss t z) :=
    dualMoment_summable ht |>.mul_left _
  have hnorm :=
    hmajor.of_nonneg_of_le (fun z => norm_nonneg _) hpoint
  have hsum := norm_tsum_le_tsum_norm hnorm
  have htsum := Summable.tsum_le_tsum hpoint hnorm hmajor
  have hvar := dualVar_summable hη hq
  exact le_trans
    (le_of_eq_of_le (by
        rw [hvar.tsum_sub <| dualFixed_summable hη hq]) <| mul_le_mul_of_nonneg_left hsum hη.le)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left htsum hη.le) <| by
      rw [tsum_mul_left]
      ring

private theorem dual_moment_reindex (t : ℝ) :
    (∑' z : ℤ × ℤ, dualQ z * dualRealGauss t z) =
      ∑' z : ℤ × ℤ,
        RankTwoPoisson.eisQ z * GaussianMoment.realGauss t z := by
  let e :=
    Equiv.prodCongr (Equiv.refl ℤ) <| Equiv.neg ℤ
  exact Eq.trans (by
      apply tsum_congr
      intro z
      have hQ : RankTwoPoisson.eisQ (e z) = dualQ z := by
        rcases z with ⟨k,l⟩
        change (k : ℝ) ^ 2 - (k : ℝ) * ((-l : ℤ) : ℝ) +
          ((-l : ℤ) : ℝ) ^ 2 =
          (k : ℝ) ^ 2 + (k : ℝ) * (l : ℝ) + (l : ℝ) ^ 2
        push_cast
        ring
      simp only [GaussianMoment.realGauss, dualRealGauss, hQ])
    <| e.tsum_eq fun z =>
        RankTwoPoisson.eisQ z * GaussianMoment.realGauss t z

theorem normalized_dual_phase_sum_error_tendsto_zero {a b : ℝ}
    (hq : 0 < q a b) :
    Tendsto
      (fun η : ℝ =>
        η * ‖(∑' z : ℤ × ℤ, dualVarTerm η a b z) -
          (∑' z : ℤ × ℤ, dualFixedTerm η a b z)‖)
      (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
  let K := q a b / 8
  have hmoment :
      Tendsto
        (fun η : ℝ => η ^ 3 *
          (∑' z : ℤ × ℤ,
            dualQ z * dualRealGauss (η * q a b / 8) z))
        (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
    convert GaussianMoment.scaled_moment_vanishes_const K <| by dsimp [K]; positivity using 1
    funext η
    dsimp [K]
    rw [dual_moment_reindex]
    ring_nf
  have hright :
      Tendsto
        (fun η : ℝ => phaseErrorConstant a b * η ^ 3 *
          (∑' z : ℤ × ℤ,
            dualQ z * dualRealGauss (η * q a b / 8) z))
        (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
    convert hmoment.const_mul <| phaseErrorConstant a b using 1
    · funext η
      ring
    · simp
  have hr_lim : Tendsto (r · a b)
      (𝓝[>] (0 : ℝ)) <| 𝓝 (1 : ℝ) := by
    have hc : ContinuousAt (r · a b) 0 := by
      unfold r
      fun_prop
    simpa [r] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrle : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), r η a b ≤ 2 := by
    exact hr_lim.eventually <| eventually_le_nhds <| by norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hright
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact mul_nonneg hη.le <| norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin, hrle] with η hη hbound
    exact normalized_dual_phase_sum_error hη hq hbound

theorem dualGaussian_eq_dualVarTerm {η a b : ℝ}
    (hη : 0 < η) (hq : 0 < q a b) (z : ℤ × ℤ) :
    RankTwoComplex.dualGaussian (A η a b) (B η a b) (D η a b) z =
      dualVarTerm η a b z := by
  rw [dualGaussian_explicit hη hq z]
  have hQ :
      (z.1 : ℂ) ^ 2 + (z.1 : ℂ) * (z.2 : ℂ) + (z.2 : ℂ) ^ 2 =
        (dualQ z : ℂ) := by
    dsimp [dualQ]
    push_cast
    ring
  have hT :
      ((a-b : ℝ) : ℂ) * (z.1 : ℂ) ^ 2 +
        2 * (a : ℂ) * (z.1 : ℂ) * (z.2 : ℂ) +
        (b : ℂ) * (z.2 : ℂ) ^ 2 =
        (dualTrace a b z : ℂ) := by
    dsimp [dualTrace]
    push_cast
    ring
  rw [hQ, hT]
  have harg :
      -(Real.pi : ℂ) *
        ((η : ℂ) * (q a b : ℂ) / (4 * (r η a b : ℂ)) *
          (dualQ z : ℂ) +
          Complex.I / (2 * (r η a b : ℂ)) * (dualTrace a b z : ℂ)) =
      ((-Real.pi * (η * q a b / (4 * r η a b)) * dualQ z : ℝ) : ℂ) +
        Complex.I * ((phaseAngle a b z / r η a b : ℝ) : ℂ) := by
    dsimp [phaseAngle]
    push_cast
    field_simp [show (r η a b : ℂ) ≠ 0 by
      exact_mod_cast r_pos hη hq |>.ne']
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  rfl

end OscSpecial

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

theorem osc_q_eq_eis_norm_sq (a b : ℤ) :
    OscSpecial.q (a : ℝ) (b : ℝ) =
      ‖eisEmbedding <| ActualEisensteinCoordinates.eval a b‖ ^ 2 := by
  rw [eisEmbedding_eval_norm_sq]
  dsimp [OscSpecial.q]
  push_cast
  ring

theorem two_coordinate_norm_four :
    let a := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b := ActualEisensteinCoordinates.coords (2 : O) |>.2
    ((a*a-a*b+b*b : ℤ) : ℝ) = 4 := by
  rw [show (2 : O) = ActualEisensteinCoordinates.eval 2 0 by
    simp [ActualEisensteinCoordinates.eval], ShortDraftLatticeCount.coords_eval]
  norm_num

end ActualEisensteinCubic

theorem abel_transfer (P V W : ℝ → ℂ) (p w : ℂ)
    (hP : Tendsto P (𝓝[>] (0 : ℝ)) <| 𝓝 p)
    (hW : Tendsto (fun η : ℝ => (η : ℂ) * W η) (𝓝[>] (0 : ℝ)) <| 𝓝 w)
    (hE : Tendsto (fun η => η * ‖V η - W η‖)
      (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ)) :
    Tendsto (fun η : ℝ => (η : ℂ) * (P η * V η))
      (𝓝[>] (0 : ℝ)) <| 𝓝 <| p * w := by
  have hV : Tendsto (fun η : ℝ => (η : ℂ) * V η)
      (𝓝[>] (0 : ℝ)) <| 𝓝 w := by
    convert hW.add <| by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun η : ℝ => ‖(η : ℂ) * (V η - W η)‖) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun η => η * ‖V η - W η‖) := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      exact hE.congr' heq.symm using 1
    · ring
    · simp
  convert hP.mul hV using 1
  · funext η; ring

namespace ActualEisensteinCubic

section
open EisensteinEmbedding ConcreteTraceCRT

private theorem breveE_norm_one_all (z : ℂ) :
    ‖ShortDraftTrace.breveE z‖ = 1 := by
  change ‖Complex.exp <| 2 * Real.pi * Complex.I * (z + star z)‖ = 1
  rw [Complex.norm_exp]
  simp

theorem fixedDualPhase_norm_one (c y : O) :
    ‖fixedDualPhase c y‖ = 1 := by
  exact breveE_norm_one_all _

end
open EisensteinEmbedding ConcreteTraceCRT

theorem variableDualPhase_abel_limit (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' y : O, fixedDualPhase c y *
        Complex.exp (-(Real.pi : ℂ) *
          (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
          (‖eisEmbedding y‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 <| K * ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r)) := by
  let h2 : (2 : O) ≠ 0 := by norm_num
  let := finite_quotient_span h2
  let : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
  let c := ActualEisensteinCoordinates.eval a b
  let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
  let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
  let L2 := ((2 / (Real.sqrt 3 *
    ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
  let K := ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2
  let W (η : ℝ) (y : O) := Complex.exp
    <| -(Real.pi : ℂ) *
      (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
      (‖eisEmbedding y‖ ^ 2 : ℂ)
  have hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ) := by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by simpa only [pow_two] using (coordinate_norm_pos_of_nonzero a b hc))
  have hfiber (r : O ⧸ ⟮(2 : O)⟯) :
      Tendsto (fun η : ℝ => (η : ℂ) *
        (∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w)))
        (𝓝[>] (0 : ℝ)) <| 𝓝 K := by
    let F : ℝ → ℂ := fun t => ∑' w : O,
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
        (‖eisEmbedding <| GaussianShiftedPartition.representative 2 r + 2*w‖ ^ 2 : ℂ))
    have h := OscSpecial.abel_mass_dual_scale (a : ℝ) (b : ℝ) hq F L2 <| by
      simpa only [F, L2, a2, b2] using
        actual_O_fiber_gaussian_mass (2 : O)
          (GaussianShiftedPartition.representative 2 r) h2
    simpa only [W, F, K] using h
  have hsum : Tendsto (fun η : ℝ =>
      ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w))))
      (𝓝[>] (0 : ℝ))
      <| 𝓝 <| ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * K := by
    apply tendsto_finsetSum Finset.univ
    intro r hr
    exact hfiber r |>.const_mul _
  have hpoint (η : ℝ) (hη : 0 < η) :
      (η : ℂ) * (∑' y : O, fixedDualPhase c y * W η y) =
      ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w))) := by
    have hrpos : 0 < OscSpecial.r η (a : ℝ) (b : ℝ) := by
      unfold OscSpecial.r
      positivity
    have htpos : 0 < OscSpecial.dualScale η (a : ℝ) (b : ℝ) := by
      unfold OscSpecial.dualScale
      positivity
    have hbase := eis_gaussian_summable htpos |>.norm
    have hpart := fixedDualPhase_weighted_partition c (W η) <| by
      apply hbase.of_norm_bounded
      intro y
      simp only [norm_mul]
      have hp : ‖fixedDualPhase c y‖ = 1 := fixedDualPhase_norm_one c y
      rw [hp, one_mul]
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have heq : (fun η : ℝ => (η : ℂ) *
      (∑' y : O, fixedDualPhase c y * W η y)) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun η : ℝ => ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) *
        ((η : ℂ) * (∑' w : O, W η
          (GaussianShiftedPartition.representative 2 r + 2*w)))) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hpoint η hη
  have hlim := hsum.congr' heq.symm
  have hKsum :
      (∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) * K) =
      K * ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r) := by
    rw [← Finset.sum_mul, mul_comm]
  rw [hKsum] at hlim
  exact hlim

end ActualEisensteinCubic

namespace ActualEisensteinCubic

section
open ConcreteTraceCRT

theorem actual_fixed_kernel_eq_dualFixedTerm
    (a b k l : ℤ) (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let y : O := dualFrequencyEquiv (k,l)
    Complex.exp (-(Real.pi : ℂ) *
        (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
        (‖eisEmbedding y‖ ^ 2 : ℂ)) *
      fixedDualPhase c y =
      OscSpecial.dualFixedTerm η (a : ℝ) (b : ℝ) (k,l) := by
  let c := ActualEisensteinCoordinates.eval a b
  let y := dualFrequencyEquiv (k,l)
  have hreal : Complex.exp (-(Real.pi : ℂ) *
        (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
        (‖eisEmbedding y‖ ^ 2 : ℂ)) =
      (OscSpecial.dualAmp η (a : ℝ) (b : ℝ) (k,l) : ℂ) := by
    rw [show (‖eisEmbedding y‖ : ℂ)^2 =
      ((k^2+k*l+l^2 : ℤ) : ℂ) by
      exact_mod_cast dualFrequencyEquiv_norm_sq k l]
    dsimp [OscSpecial.dualAmp, OscSpecial.dualScale, OscSpecial.dualQ]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hphase : fixedDualPhase c y =
      Complex.exp (Complex.I *
        (OscSpecial.phaseAngle (a : ℝ) (b : ℝ) (k,l) : ℂ)) := by
    have harg : fixedDualPhase c y =
        Complex.exp (-(2 * Real.pi * Complex.I *
          (((a-b)*k^2+2*a*k*l+b*l^2 : ℤ) : ℂ)) / (4 : ℂ)) := by
      change ShortDraftTrace.breveE
        (eisEmbedding (-(ActualEisensteinCoordinates.eval a b *
          ActualEisensteinCoordinates.eval (k+l) k^2)) /
          eisLam / (4 : ℂ)) = _
      simpa using (breveE_dual_quadratic_real_scale 1 a b k l)
    rw [harg]
    congr 1
    dsimp [OscSpecial.phaseAngle, OscSpecial.dualTrace]
    push_cast
    ring
  dsimp only
  rw [hreal, hphase]
  rfl

section
variable (a b : ℤ) (η : ℝ) (y : O)

noncomputable def actualVariableDualKernel : ℂ :=
  Complex.exp (-(Real.pi : ℂ) *
    (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
    (‖eisEmbedding y‖ ^ 2 : ℂ)) *
  ShortDraftTrace.breveE
    (eisEmbedding (-(ActualEisensteinCoordinates.eval a b * y^2)) /
      eisLam /
      ((4 * OscSpecial.r η (a : ℝ) (b : ℝ) : ℝ) : ℂ))

noncomputable def actualFixedDualKernel : ℂ :=
  Complex.exp (-(Real.pi : ℂ) *
    (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
    (‖eisEmbedding y‖ ^ 2 : ℂ)) *
  fixedDualPhase (ActualEisensteinCoordinates.eval a b) y

end

private theorem dualScale_cast (η a b : ℝ) :
    (OscSpecial.dualScale η a b : ℂ) =
      (η : ℂ) * (OscSpecial.q a b : ℂ) /
        (4 * (OscSpecial.r η a b : ℂ)) := by
  dsimp [OscSpecial.dualScale]
  push_cast
  ring

variable (a b : ℤ)

theorem actual_variable_kernel_eq_dualVarTerm (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) (hη : 0 < η) (z : ℤ × ℤ) :
    actualVariableDualKernel a b η (dualFrequencyEquiv z) =
      OscSpecial.dualVarTerm η (a : ℝ) (b : ℝ) z := by
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  have h := dual_gaussian_is_actual_trace_phase
    a b z.1 z.2 hc η hη |>.symm.trans
      <| OscSpecial.dualGaussian_eq_dualVarTerm hη (by
        change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
        exact_mod_cast (show 0 < a^2-a*b+b^2 by
          simpa only [pow_two] using hqZ)) z
  unfold actualVariableDualKernel
  rw [dualScale_cast]
  exact h

theorem actual_fixed_kernel_eq_dualFixedTerm_point (η : ℝ) (z : ℤ × ℤ) :
    actualFixedDualKernel a b η (dualFrequencyEquiv z) =
      OscSpecial.dualFixedTerm η (a : ℝ) (b : ℝ) z := by
  rcases z with ⟨k,l⟩
  apply actual_fixed_kernel_eq_dualFixedTerm

theorem actual_dual_phase_error_tendsto_zero (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    Tendsto
      (fun η : ℝ => η * ‖
        (∑' y : O, actualVariableDualKernel a b η y) -
        (∑' y : O, actualFixedDualKernel a b η y)‖)
      (𝓝[>] (0 : ℝ)) <| 𝓝 (0 : ℝ) := by
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  have hbase := OscSpecial.normalized_dual_phase_sum_error_tendsto_zero <| by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by
      simpa only [pow_two] using hqZ)
  apply hbase.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  have hvar :
      (∑' y : O, actualVariableDualKernel a b η y) =
        ∑' z : ℤ × ℤ, OscSpecial.dualVarTerm η (a : ℝ) (b : ℝ) z := Eq.trans (dualFrequencyEquiv.tsum_eq <| actualVariableDualKernel a b η).symm <| by
        apply tsum_congr
        intro z
        apply actual_variable_kernel_eq_dualVarTerm <;> assumption
  have hfixed :
      (∑' y : O, actualFixedDualKernel a b η y) =
        ∑' z : ℤ × ℤ, OscSpecial.dualFixedTerm η (a : ℝ) (b : ℝ) z := Eq.trans (dualFrequencyEquiv.tsum_eq <| actualFixedDualKernel a b η).symm <| by
        apply tsum_congr
        intro z
        apply actual_fixed_kernel_eq_dualFixedTerm_point
  rw [hvar, hfixed]

end

section
open ConcreteTraceCRT

theorem actualFixedAbelLimit (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' y : O, actualFixedDualKernel a b η y))
      (𝓝[>] (0 : ℝ))
      (𝓝 <| K * ∑ r : O ⧸ ⟮(2 : O)⟯,
        fixedDualPhase c (GaussianShiftedPartition.representative 2 r)) := by
  simpa only [actualFixedDualKernel, mul_comm] using
    variableDualPhase_abel_limit a b hc

end

section
open ConcreteTraceCRT

theorem actual_oscillatory_poisson_kernel
    (a b : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    let c : O := ActualEisensteinCoordinates.eval a b
    (∑' z : O,
      eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc
        (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ))) =
      1 / (OscSpecial.R η (a : ℝ) (b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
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
open ConcreteTraceCRT

variable (a b : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
include hc

theorem actualVariableAbelLimit :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2
    Tendsto (fun η : ℝ => (η : ℂ) *
      (1 / (OscSpecial.R η (a : ℝ) (b : ℝ) : ℂ) ^ (1/2 : ℂ) *
        (∑' y : O, actualVariableDualKernel a b η y)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt (OscSpecial.q (a : ℝ) (b : ℝ)) / 2 : ℝ) : ℂ) *
        (K * ∑ r : O ⧸ ⟮(2 : O)⟯,
          fixedDualPhase c (GaussianShiftedPartition.representative 2 r)))) := by
  have hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ) := by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by
      simpa only [pow_two] using (coordinate_norm_pos_of_nonzero a b hc))
  exact abel_transfer
    (fun η => 1 / (OscSpecial.R η (a : ℝ) (b : ℝ) : ℂ) ^ (1/2 : ℂ))
    (∑' y : O, actualVariableDualKernel a b · y)
    (∑' y : O, actualFixedDualKernel a b · y)
    _ _ (OscSpecial.prefactor_tendsto hq)
    (actualFixedAbelLimit a b hc)
    <| actual_dual_phase_error_tendsto_zero a b hc

theorem actualOriginalAbelDualLimit :
    letI : Finite <| O ⧸ ⟮(2 : O)⟯ :=
      finite_quotient_span (by norm_num : (2 : O) ≠ 0)
    letI : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
    let c : O := ActualEisensteinCoordinates.eval a b
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    let L2 : ℂ := ((2 / (Real.sqrt 3 *
      ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
    let K : ℂ := ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) * L2
    Tendsto (fun η : ℝ => (η : ℂ) *
      (∑' z : O,
        eisTraceModChar ShortDraftTrace.breveE
          ConcreteBreveE.breveE_period_coordinates c hc
          (Ideal.Quotient.mk ⟮c⟯ z ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
          (‖eisEmbedding z‖ ^ 2 : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt (OscSpecial.q (a : ℝ) (b : ℝ)) / 2 : ℝ) : ℂ) *
        (K * ∑ r : O ⧸ ⟮(2 : O)⟯,
          fixedDualPhase c (GaussianShiftedPartition.representative 2 r)))) := by
  apply actualVariableAbelLimit a b hc |>.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [actual_oscillatory_poisson_kernel a b hc η hη]

end

section

theorem dual_abel_coefficient (a b : ℤ)
    (hq : 0 < OscSpecial.q (a : ℝ) (b : ℝ)) :
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    ((4 / OscSpecial.q (a : ℝ) (b : ℝ) : ℝ) : ℂ) *
      ((2 / (Real.sqrt 3 *
        ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ) =
      ((2 / (Real.sqrt 3 * OscSpecial.q (a : ℝ) (b : ℝ)) : ℝ) : ℂ) := by
  dsimp only
  rw [two_coordinate_norm_four]
  have hqC : (OscSpecial.q (a : ℝ) (b : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hsC : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt <| Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
  push_cast
  ring

theorem full_dual_abel_coefficient (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let q : ℝ := OscSpecial.q (a : ℝ) (b : ℝ)
    let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
    let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
    ((Real.sqrt q / 2 : ℝ) : ℂ) *
      (((4 / q : ℝ) : ℂ) *
        ((2 / (Real.sqrt 3 *
          ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)) =
      ((2 / (Real.sqrt 3 * ‖ConcreteTraceCRT.eisEmbedding c‖) : ℝ) : ℂ) / 2 := by
  dsimp only
  have hqZ := coordinate_norm_pos_of_nonzero a b hc
  rw [dual_abel_coefficient a b <| by
    change 0 < (a : ℝ)^2 - (a : ℝ)*(b : ℝ)+(b : ℝ)^2
    exact_mod_cast (show 0 < a^2-a*b+b^2 by simpa only [pow_two] using hqZ)]
  have hqnorm := osc_q_eq_eis_norm_sq a b
  rw [show Real.sqrt (OscSpecial.q (a : ℝ) (b : ℝ)) =
      ‖ConcreteTraceCRT.eisEmbedding
        <| ActualEisensteinCoordinates.eval a b‖ by
    rw [hqnorm, Real.sqrt_sq_eq_abs, abs_of_nonneg <| norm_nonneg _], hqnorm]
  have hn : (‖ConcreteTraceCRT.eisEmbedding
      <| ActualEisensteinCoordinates.eval a b‖ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt <| norm_pos_iff.mpr
      <| ConcreteTraceCRT.eisEmbedding_ne_zero hc)
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt <| Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3))
  push_cast
  field_simp [hn, hs]

open ConcreteTraceCRT

theorem quadraticGammaO_eq_fourTerms (a b : ℤ)
    (hc : ActualEisensteinCoordinates.eval a b ≠ 0) :
    quadraticGammaO (ActualEisensteinCoordinates.eval a b) hc =
      breveGaussianFourTerms a b := by
  let c := ActualEisensteinCoordinates.eval a b
  let n := ‖eisEmbedding c‖
  let q := OscSpecial.q (a : ℝ) (b : ℝ)
  let a2 := ActualEisensteinCoordinates.coords (2 : O) |>.1
  let b2 := ActualEisensteinCoordinates.coords (2 : O) |>.2
  let L2 := ((2 / (Real.sqrt 3 *
    ((a2*a2-a2*b2+b2*b2 : ℤ) : ℝ)) : ℝ) : ℂ)
  let :=
    finite_quotient_span (by norm_num : (2 : O) ≠ 0)
  let : Fintype <| O ⧸ ⟮(2 : O)⟯ := Fintype.ofFinite _
  let S := ∑ r : O ⧸ ⟮(2 : O)⟯,
    fixedDualPhase c (GaussianShiftedPartition.representative 2 r)
  have hEq : ((2 / (Real.sqrt 3 * n) : ℝ) : ℂ) * quadraticGammaO c hc =
      ((Real.sqrt q / 2 : ℝ) : ℂ) *
        (((4 / q : ℝ) : ℂ) * L2 * S) := by
    simpa only [c, n, q, a2, b2, L2, S, mul_assoc] using (tendsto_nhds_unique
      (original_abel_gamma_limit c hc)
      <| actualOriginalAbelDualLimit a b hc)
  have hC : ((Real.sqrt q / 2 : ℝ) : ℂ) *
      (((4 / q : ℝ) : ℂ) * L2) =
      ((2 / (Real.sqrt 3 * n) : ℝ) : ℂ) / 2 := by
    simpa only [c, n, q, a2, b2, L2] using
      full_dual_abel_coefficient a b hc
  have hA : ((2 / (Real.sqrt 3 * n) : ℝ) : ℂ) ≠ 0 := by
    have hn : 0 < n := norm_pos_iff.mpr <| eisEmbedding_ne_zero hc
    exact_mod_cast (ne_of_gt <| div_pos (by norm_num : (0 : ℝ) < 2)
      <| mul_pos (Real.sqrt_pos.2 <| by norm_num) hn)
  have hG : quadraticGammaO c hc = S / 2 := by
    apply mul_left_cancel₀ hA
    calc
      _ =
          _ := hEq
      _ = ((2 / (Real.sqrt 3 * n) : ℝ) : ℂ) / 2 * S := by rw [← mul_assoc, hC]
    ring
  change quadraticGammaO c hc = breveGaussianFourTerms a b
  exact Eq.trans hG <| fixedDualPhase_four_terms a b

end

end ActualEisensteinCubic

theorem theta_counter_lambda_eq : ActualEisensteinCubic.lambda =
    ActualEisensteinCoordinates.eval (-1) 1 := by
  rw [ActualEisensteinCubic.lambda, ActualEisensteinCoordinates.eval, show ActualEisensteinCubic.omega = ActualEisensteinCoordinates.omega by
    rfl]
  ring

end OAI
