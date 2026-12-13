module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.Hecke.Operations
public import OAI.NumberTheory.DirichletL.Detector.Compensation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhase
open ActualEisensteinCubic ActualEisensteinCoordinates QuadraticGaussRay ConcreteTraceCRT
open QuadraticAllOddCRT

def G (a : Eis) : ℂ := fixedGQuotientValue <| Ideal.Quotient.mk ⟮(4 : Eis)⟯ a

def reciprocitySign (a b : Eis) : ℂ :=
  (quadraticRaySign (residue a) <| residue b : ℂ)

theorem G_mul (a b : Eis)
    (ha : EisensteinEPrimaryPhase.odd <| residue a)
    (hb : EisensteinEPrimaryPhase.odd <| residue b) :
    G (a * b) = G a * G b * reciprocitySign a b := by
  change fixedGValue (residue <| a * b) = fixedGValue (residue a) * fixedGValue (residue b) * reciprocitySign a b
  simp only [fixedGValue, ← fixed_two_mk_eq_residue_lift]
  simp only [map_mul, mul_inv_rev, residue_mul]
  rw [quadraticRayValue_mul _ _ ha hb]
  unfold reciprocitySign
  ring

theorem reciprocitySign_mul_right (a b c : Eis) :
    reciprocitySign a (b * c) = reciprocitySign a b * reciprocitySign a c := by
  simp only [reciprocitySign, residue_mul, quadraticRaySign_mul_right, Int.cast_mul]

section
variable (a b : Eis) (ha : EisensteinEPrimaryPhase.odd <| residue a)
  (hb : EisensteinEPrimaryPhase.odd <| residue b)
include ha hb

theorem reciprocitySign_sq :
    reciprocitySign a b ^ 2 = 1 := by
  unfold reciprocitySign
  exact_mod_cast quadraticRaySign_sq (residue a) (residue b) ha hb

theorem reciprocitySign_cube_right :
    reciprocitySign a (b ^ 3) = reciprocitySign a b := by
  rw [show b ^ 3 = b ^ 2 * b by ring, reciprocitySign_mul_right,
    pow_two, reciprocitySign_mul_right]
  have hs := reciprocitySign_sq a b ha hb
  grind

end

theorem quadraticRayValue_cube (r : EisensteinEPrimaryPhase.Coord)
    (hr : EisensteinEPrimaryPhase.odd r) :
    quadraticRayValue (EisensteinEPrimaryPhase.mul
      (EisensteinEPrimaryPhase.mul r r) r) = quadraticRayValue r := by
  have he : ∀ r : EisensteinEPrimaryPhase.Coord, EisensteinEPrimaryPhase.odd r →
      quadraticRayExponent (EisensteinEPrimaryPhase.mul
        (EisensteinEPrimaryPhase.mul r r) r) = quadraticRayExponent r := by decide
  rw [quadraticRayValue_eq_fourthRoot _ <| odd_mul _ _ (odd_mul _ _ hr hr) hr,
    he r hr, ← quadraticRayValue_eq_fourthRoot r hr]

theorem G_cube (a : Eis) (ha : EisensteinEPrimaryPhase.odd <| residue a)
    (hu : IsUnit <| Ideal.Quotient.mk cubicTwoIdeal a) :
    G (a ^ 3) = quadraticRayValue (residue a) := by
  have hχ := congrArg
    (· <| Ideal.Quotient.mk cubicTwoIdeal a)
    <| cubicChar_pow_three cubicTwoIdeal cubicTwoIdeal_good
  simp only [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), MulChar.one_apply hu] at hχ
  have hc := congrArg eisEmbedding hχ
  simp only [map_pow, map_one] at hc
  change fixedGValue (residue <| a ^ 3) = quadraticRayValue (residue a)
  simp only [fixedGValue, ← fixed_two_mk_eq_residue_lift]
  simp only [map_pow, hc, inv_one, one_mul]
  rw [show a ^ 3 = a * a * a by ring, residue_mul, residue_mul]
  exact quadraticRayValue_cube (residue a) ha

end OAI.SevenEighths.ProbePhase

namespace OAI.SevenEighths.ProbeCompleted
open scoped Classical
open ActualEisensteinCubic CompletedGauss RayFourExpansion QuadraticGaussRay SecondPassArithmetic

def completedIndex (I J : EisIdeal) : Eis := primaryGenerator I * primaryGenerator J ^ 3

def completedMask (S : EisIdeals) (D I J : EisIdeal) : ℂ :=
  if D ∣ I * J ^ 3 ∧ ∀ p ∈ S, ¬p ∣ I * J ^ 3 then 1 else 0

section
variable (I J : EisIdeal)

def completedCorrection : ℂ :=
  rayMask (completedIndex I J) *
    star (fixedGQuotientValue
      <| Ideal.Quotient.mk ⟮(4 : Eis)⟯ <| completedIndex I J)

theorem completedCorrection_eq_phase :
    completedCorrection I J = rayMask (completedIndex I J) *
      star (ProbePhase.G <| completedIndex I J) := rfl

end

theorem completedMask_norm_le_one (S : EisIdeals) (D I J : EisIdeal) :
    ‖completedMask S D I J‖ ≤ 1 := by
  unfold completedMask
  split_ifs <;> norm_num

theorem completedCorrection_norm_le_two (I J : EisIdeal) :
    ‖completedCorrection I J‖ ≤ 2 := by
  have hm : ‖rayMask <| completedIndex I J‖ ≤ 1 := by
    unfold rayMask
    split_ifs <;> norm_num
  unfold completedCorrection
  rw [norm_mul, norm_star]
  exact mul_le_mul hm (fixedGQuotientValue_norm_le_two _) (norm_nonneg _) (by norm_num) |>.trans_eq
    <| by norm_num

section
variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (X : ℝ)

section
variable (I J : EisIdeal)

def markedSummand : ℂ :=
  completedMask S D I J * summand Ψ W X I J

def correctedSummand : ℂ :=
  completedCorrection I J * markedSummand S D Ψ W X I J

end

def markedCompletedT : ℂ :=
  ∑' p : EisIdeal × EisIdeal, markedSummand S D Ψ W X p.1 p.2

def correctedCompletedT : ℂ :=
  ∑' p : EisIdeal × EisIdeal, correctedSummand S D Ψ W X p.1 p.2

end

def correctionCoeff (χ : RayCharacter) : ℂ :=
  phaseCoeff (fun r => star <| fixedGQuotientValue r) χ

section
variable (I J : EisIdeal)

theorem completedIndex_eq_primaryGenerator :
    completedIndex I J = primaryGenerator (I * J ^ 3) := by
  simp only [completedIndex, primaryGenerator_mul, CubicEisenstein.primaryGenerator_pow]

theorem completedCorrection_expansion :
    completedCorrection I J =
      ∑ χ : RayCharacter, correctionCoeff χ * rayCharacter χ (completedIndex I J) := phase_expansion (fun r => star <| fixedGQuotientValue r) <| completedIndex I J

end

variable (S : EisIdeals)

theorem correctedSummand_ray_expansion (D I J : EisIdeal)
    (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (X : ℝ) :
    correctedSummand S D Ψ W X I J =
      ∑ χ : RayCharacter, correctionCoeff χ *
        markedSummand S D (rayMonoid χ * Ψ) W X I J := by
  unfold correctedSummand
  rw [completedCorrection_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ _
  unfold markedSummand
  rw [CanonicalRowCompletion.summand_mul_fixed_twist]
  simp only [rayMonoid_apply, completedIndex]
  ring

variable (D : EisIdeal) (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X)
include hW hX

theorem markedSummand_summable :
    Summable fun p : EisIdeal × EisIdeal => markedSummand S D Ψ W X p.1 p.2 := by
  apply summable_of_hasFiniteSupport
  apply completedT_finite_support Ψ W hW X hX |>.subset
  intro p hp
  exact fun hz => hp <| by simp only [markedSummand, hz, mul_zero]

theorem correctedSummand_summable :
    Summable fun p : EisIdeal × EisIdeal => correctedSummand S D Ψ W X p.1 p.2 := by
  apply summable_of_hasFiniteSupport
  apply completedT_finite_support Ψ W hW X hX |>.subset
  intro p hp
  exact fun hz => hp <| by simp only [correctedSummand, markedSummand, hz, mul_zero]

theorem correctedCompletedT_ray_expansion :
    correctedCompletedT S D Ψ W X =
      ∑ χ : RayCharacter, correctionCoeff χ *
        markedCompletedT S D (rayMonoid χ * Ψ) W X := by
  unfold correctedCompletedT
  simp_rw [correctedSummand_ray_expansion]
  rw [Summable.tsum_finsetSum fun χ _ =>
    markedSummand_summable S D (rayMonoid χ * Ψ) W hW X hX |>.mul_left <| correctionCoeff χ]
  simp only [tsum_mul_left, markedCompletedT]

end OAI.SevenEighths.ProbeCompleted

namespace OAI.SevenEighths.ProbeRow
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open InitialMeanSquare ProbeCompleted

section
variable (η : HeckeFamily.Character)

def targetMonoid : Eis →* ℂ where
  toFun := HeckeFamily.elementCoeff η
  map_one' := HeckeFamily.elementCoeff_one η
  map_mul' := HeckeFamily.elementCoeff_mul η

theorem targetMonoid_norm_le_one (a : Eis) :
    ‖targetMonoid η a‖ ≤ 1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype <| Eis ⧸ η.modulus := Fintype.ofFinite _
  apply FiniteRayExpansion.norm_char_le_one

variable (Xi : Eis →* ℂ)

section
variable (s : Eis) (hs : Supported ⟮s⟯)

def rowCoefficient (m : Eis) : Eis →* ℂ :=
  targetMonoid η * conjugateMonoid Xi * reciprocityPhaseMonoid s hs *
    (idealRowHom m).toMonoidHom.comp principalIdealHom.toMonoidHom

theorem rowCoefficient_apply (m a : Eis) :
    rowCoefficient η Xi s hs m a = HeckeFamily.elementCoeff η a * star (Xi a) *
      sexticReciprocityPhase s a * idealRowHom m ⟮a⟯ := rfl

end

theorem rowCoefficient_norm_le_one
    (hXi : ∀ a, ‖Xi a‖ ≤ 1) (s : Eis) (hs : Supported ⟮s⟯) (m a : Eis) :
    ‖rowCoefficient η Xi s hs m a‖ ≤ 1 := by
  rw [rowCoefficient_apply]
  simp only [norm_mul, norm_star]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans <| idealRowHom_norm _ _
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans <| sexticReciprocityPhase_norm _ _
  exact mul_le_of_le_one_left (norm_nonneg _) (targetMonoid_norm_le_one η a) |>.trans <| hXi a

end

variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis →* ℂ)

def spectralSummand (t : ℂ) (I J : EisIdeal) : ℂ :=
  completedMask S D I J * completedCorrection I J *
    (columnWeight Ψ I / (Real.sqrt <| Ideal.absNorm I : ℂ)) * cubeWeight Ψ J *
      (CubicEisenstein.fullIdealWeight t I * CubicEisenstein.fullIdealWeight (3 * t) J)

def spectralRow (t : ℂ) : ℂ :=
  ∑' p : EisIdeal × EisIdeal, spectralSummand S D Ψ t p.1 p.2

variable (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (t : ℂ)
include hΨ

theorem spectralSummand_norm_le (I J : EisIdeal) :
    ‖spectralSummand S D Ψ t I J‖ ≤
      2 * (‖CubicEisenstein.fullIdealWeight t I‖ *
        ‖CubicEisenstein.fullIdealWeight (3 * t) J‖) := by
  have hmc : ‖completedMask S D I J * completedCorrection I J‖ ≤ 2 := by
    rw [norm_mul]
    exact mul_le_mul (completedMask_norm_le_one S D I J)
      (completedCorrection_norm_le_two I J) (norm_nonneg _) (by norm_num) |>.trans_eq <| by norm_num
  have hcol := columnWeight_div_sqrt_norm_le_one Ψ hΨ I
  have hc : ‖completedMask S D I J * completedCorrection I J *
      (columnWeight Ψ I / (Real.sqrt <| Ideal.absNorm I : ℂ)) * cubeWeight Ψ J‖ ≤ 2 := by
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) <| norm_nonneg _) (cubeWeight_norm_le_one Ψ hΨ J) |>.trans
      <| mul_le_of_le_one_right (norm_nonneg _) hcol |>.trans hmc
  unfold spectralSummand
  simpa only [norm_mul] using mul_le_mul_of_nonneg_right hc <| mul_nonneg
    (norm_nonneg <| CubicEisenstein.fullIdealWeight t I)
    <| norm_nonneg <| CubicEisenstein.fullIdealWeight (3 * t) J

theorem spectralRow_summable (ht : 1 < t.re) :
    Summable fun p : EisIdeal × EisIdeal => spectralSummand S D Ψ t p.1 p.2 := by
  have ht3 : 1 < (3 * t).re := by
    norm_num [Complex.mul_re]
    linarith
  have h1 := CubicEisenstein.fullIdealWeight_summable_norm t ht
  have h3 := CubicEisenstein.fullIdealWeight_summable_norm (3 * t) ht3
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => spectralSummand_norm_le S D Ψ hΨ t p.1 p.2)
    <| h1.mul_of_nonneg h3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) |>.mul_left 2

end OAI.SevenEighths.ProbeRow

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open CubicEisenstein ProbeRow

structure CalibrationData where
  excluded : EisIdeals
  generator : Eis
  generator_ne_zero : generator ≠ 0
  residue : MulChar (Eis ⧸ ⟮generator⟯) ℂ

def elementNorm (a : Eis) : ℝ := Ideal.absNorm ⟮a⟯

section
variable (C : CalibrationData)

def CalibrationData.residueMonoid : Eis →* ℂ :=
  C.residue.toMonoidHom.comp (Ideal.Quotient.mk ⟮C.generator⟯).toMonoidHom

def CalibrationData.Xi : Eis →* ℂ :=
  C.residueMonoid * (idealRowHom C.generator).toMonoidHom.comp principalIdealHom.toMonoidHom

def CalibrationData.tau : ℂ :=
  (∑' d : Eis ⧸ ⟮C.generator⟯, C.residue d *
    quotientTrace C.generator C.generator_ne_zero d) /
      (Real.sqrt <| elementNorm C.generator : ℂ)

end

def sexticGauss (s : Eis) (hs : s ≠ 0) (h : Eis) : ℂ :=
  ∑' d : Eis ⧸ ⟮s⟯,
    idealRowHom (GaussianShiftedPartition.representative s d) ⟮s⟯ *
      quotientTrace s hs (Ideal.Quotient.mk _ h * d)

theorem sexticGauss_coefficient_mk (s a : Eis) :
    idealRowHom (GaussianShiftedPartition.representative s
      <| Ideal.Quotient.mk ⟮s⟯ a) ⟮s⟯ =
      idealRowHom a ⟮s⟯ := by
  apply idealRowHom_congr_mod
  apply Ideal.Quotient.eq.mp
  exact GaussianShiftedPartition.representative_spec _ _

def verticalIntegral (σ : ℝ) (F : ℂ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((σ : ℂ) + y * Complex.I)

def markedPhysicalProbe (η : HeckeFamily.Character) (C : CalibrationData)
    (D : EisIdeal) (W₀ W₁ : ℝ → ℂ) (X Y Z : ℝ) : ℂ :=
  (Y : ℂ)⁻¹ * ∑' s : {I : EisIdeal // Supported I},
    if ∀ p ∈ C.excluded, ¬p ∣ s.val then
      let a := primaryGenerator s.val
      let ha := supported_primaryGenerator_ne_zero s.val s.property
      let has := supported_span_primaryGenerator_iff s.val |>.mpr s.property
      let q_s : ℝ := Ideal.absNorm s.val
      W₁ (q_s / Y) * idealRowHom C.generator s.val /
        (C.tau * C.residueMonoid a * (Real.sqrt <| elementNorm C.generator * q_s * X : ℂ)) *
      ∑' m : Eis,
        C.residueMonoid m * (Real.sqrt q_s : ℂ)⁻¹ * sexticGauss a ha (-m) *
          W₀ (elementNorm m / (elementNorm C.generator * q_s * X)) *
          verticalIntegral 4 (fun t => (Z : ℂ) ^ t * Complex.exp (t ^ 2) *
            spectralRow C.excluded D (rowCoefficient η C.Xi a has m) t)
    else 0

section
variable {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData) (W₀ W₁ : ℝ → ℂ)
  (p : Fin K → Eis)

def slotProduct (J : Finset <| Fin K) : Eis := ∏ i ∈ J, p i

def compensatedTuple (X Y Z : ℝ) : ℂ :=
  ProbeCompensation.tupleOperation p elementNorm (HeckeFamily.elementCoeff η)
    (fun a => markedPhysicalProbe η C ⟮a⟯ W₀ W₁) X Y Z

end

@[simp] theorem elementNorm_one : elementNorm (1 : Eis) = 1 := by
  simp [elementNorm]

attribute [local irreducible] markedPhysicalProbe

def compensatedPhysicalProbe {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData)
    (W₀ W₁ : ℝ → ℂ) (slotPrimes : Fin K → Finset Eis)
    (slotWindow : Fin K → ℝ → ℂ) (slotScale : Fin K → ℝ) (X Y Z : ℝ) : ℂ :=
  ∑ p : ((i : Fin K) → {a : Eis // a ∈ slotPrimes i}),
    (∏ i : Fin K, slotWindow i (elementNorm (p i).val / slotScale i)) *
      compensatedTuple η C W₀ W₁ (fun i => p i |>.val) X Y Z

end OAI.SevenEighths.ProbePhysical
