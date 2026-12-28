module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Hecke.Family
public import OAI.NumberTheory.DirichletL.Detector.Completed

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRow

open CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve InitialMeanSquare ProbeCompleted

local notation "O" => ActualEisensteinCubic.O

section
variable (η : HeckeFamily.Character)

def targetMonoid : O →* ℂ where
  toFun := HeckeFamily.elementCoeff η
  map_one' := HeckeFamily.elementCoeff_one η
  map_mul' := HeckeFamily.elementCoeff_mul η

theorem targetMonoid_norm_le_one (a) :
    ‖targetMonoid η a‖ ≤ 1 := by
  let : Finite (O ⧸ η.modulus) := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
  let : Fintype (O ⧸ η.modulus) := Fintype.ofFinite _
  exact FiniteRayExpansion.norm_char_le_one η.residue (Ideal.Quotient.mk η.modulus a)

section
variable (Xi : O →* ℂ)

section
variable (s : O) (hs : Supported (Ideal.span {s})) (m : O)

def rowCoefficient  :=
  targetMonoid η * conjugateMonoid Xi * reciprocityPhaseMonoid s hs *
    (idealRowHom m).toMonoidHom.comp principalIdealHom.toMonoidHom

theorem rowCoefficient_apply (a) :
    rowCoefficient η Xi s hs m a = HeckeFamily.elementCoeff η a * star (Xi a) *
      sexticReciprocityPhase s a * idealRowHom m (Ideal.span {a}) := rfl

end

theorem rowCoefficient_norm_le_one
    (hXi : ∀ a, ‖Xi a‖ ≤ 1) (s : O) (hs : Supported (Ideal.span {s})) (m a) :
    ‖rowCoefficient η Xi s hs m a‖ ≤ 1 := by
  rw [rowCoefficient_apply]
  simp only [norm_mul, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (idealRowHom_norm _ _)
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (sexticReciprocityPhase_norm _ _)
  exact (mul_le_of_le_one_left (norm_nonneg _) (targetMonoid_norm_le_one η a)).trans (hXi a)

end

end

variable (S : Finset (Ideal O)) (D : Ideal O) (Ψ : O →* ℂ)

section
variable (t : ℂ)

def spectralSummand (I J)  :=
  completedMask S D I J * completedCorrection I J *
    (columnWeight Ψ I / Real.sqrt (Ideal.absNorm I)) * cubeWeight Ψ J *
      (CubicEisenstein.fullIdealWeight t I * CubicEisenstein.fullIdealWeight (3 * t) J)

def spectralRow  :=
  ∑' p : Ideal O × Ideal O, spectralSummand S D Ψ t p.1 p.2

end

variable (hΨ : ∀ a, ‖Ψ a‖ ≤ 1) (t : ℂ)
include hΨ

theorem spectralSummand_norm_le (I J) :
    ‖spectralSummand S D Ψ t I J‖ ≤
      2 * (‖CubicEisenstein.fullIdealWeight t I‖ *
        ‖CubicEisenstein.fullIdealWeight (3 * t) J‖) := by
  have hmc : ‖completedMask S D I J * completedCorrection I J‖ ≤ 2 := by
    rw [norm_mul]
    exact (mul_le_mul (completedMask_norm_le_one S D I J)
      (completedCorrection_norm_le_two I J) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hcol := columnWeight_div_sqrt_norm_le_one Ψ hΨ I
  have hcube := cubeWeight_norm_le_one Ψ hΨ J
  unfold spectralSummand
  simpa  using mul_le_mul_of_nonneg_right (show ‖completedMask S D I J * completedCorrection I J * (columnWeight Ψ I / (Real.sqrt (Ideal.absNorm I) : ℂ)) * cubeWeight Ψ J‖ ≤ 2 by
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcube).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hcol).trans hmc)) (mul_nonneg
    (norm_nonneg (CubicEisenstein.fullIdealWeight t I))
    (norm_nonneg (CubicEisenstein.fullIdealWeight (3 * t) J)))

theorem spectralRow_summable (ht : 1 < t.re) :
    Summable (fun p : Ideal O × Ideal O => spectralSummand S D Ψ t p.1 p.2) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => spectralSummand_norm_le S D Ψ hΨ t p.1 p.2)
    (((CubicEisenstein.fullIdealWeight_summable_norm t ht).mul_of_nonneg (CubicEisenstein.fullIdealWeight_summable_norm (3 * t) (by
            norm_num [Complex.mul_re]
            linarith)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left 2)
