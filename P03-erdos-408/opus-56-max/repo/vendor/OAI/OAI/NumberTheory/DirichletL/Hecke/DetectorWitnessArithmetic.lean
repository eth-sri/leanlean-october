module

public import OAI.NumberTheory.DirichletL.Hecke.Euler

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorWitnessArithmetic

open HeckeFamily UniqueFactorizationMonoid CompletedGauss

local notation "O" => HeckeFamily.O

def cutoffCoefficient (V : ℝ → ℂ) (D) (I : Ideal O)  :=
  if I = 0 then 0 else
    ∑' p : MulFiber I, moebius p.val.1 * V (Ideal.absNorm p.val.1 / D)

variable (χ : Character) (V : ℝ → ℂ) (D : ℝ)

section
variable (s : ℂ)

theorem weighted_fiber (I : Ideal O) :
    ∑' p : MulFiber I, moebius p.val.1 * V (Ideal.absNorm p.val.1 / D) *
      IdealEuler.weighted (idealCoeff χ) s (p.val.1 * p.val.2) =
      cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I := by
  by_cases hI : I = 0
  · subst I
    have hz (p : MulFiber 0) : IdealEuler.weighted (idealCoeff χ) s (p.val.1 * p.val.2) = 0 := by
      grind
    simp [hz, cutoffCoefficient]
  · rw [cutoffCoefficient, ite_eq_right hI, ← tsum_mul_right]
    grind

def exponentialTerm (Y : ℝ) (I)  :=
  cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I *
    Complex.exp (- (Ideal.absNorm I : ℝ) / Y)

end

theorem exponentialTerm_tail (hD : 2 ≤ D)
    (hV : ∀ x, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x, 2 ≤ x → V x = 0) (s) (Y) (I) :
    exponentialTerm χ V D s Y I * (1 - V (2 * Ideal.absNorm I / D)) =
      exponentialTerm χ V D s Y I - if I = 1 then Complex.exp (-1 / Y) else 0 := by
  have h := show cutoffCoefficient V D I * (1 - V (2 * (Ideal.absNorm I : ℝ) / D)) = cutoffCoefficient V D I - if I = 1 then 1 else 0 by
      have hD0 : 0 < D := by linarith
      by_cases hI : (Ideal.absNorm I : ℝ) ≤ D
      · rw [show cutoffCoefficient V D I = if I = 1 then 1 else 0 by
          by_cases hI0 : I = 0
          · simp [cutoffCoefficient, hI0]
          · rw [cutoffCoefficient, ite_eq_right hI0, show (fun p : MulFiber I => (moebius p.val.1 : ℂ) * V ((Ideal.absNorm p.val.1 : ℝ) / D)) = fun p => (moebius p.val.1 : ℂ) by
                funext p
                rw [hV _ (div_nonneg (by positivity) hD0.le) ((div_le_one hD0).mpr ?_), mul_one]
                exact (by exact_mod_cast (by
                    apply Nat.le_of_dvd
                      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0))
                    exact map_dvd Ideal.absNorm ⟨p.val.2, p.property.symm⟩) : (Ideal.absNorm p.val.1 : ℝ) ≤ Ideal.absNorm I).trans hI]
            exact mulFiber_moebius_sum I hI0]
        by_cases hI1 : I = 1
        · subst I
          simp only [map_one, Nat.cast_one, mul_one, ite_true, one_mul, sub_self]
          rw [hV _ (by positivity) ((div_le_one hD0).mpr hD), sub_self]
        grind
      · have hv : V (2 * Ideal.absNorm I / D) = 0 := by
          apply hVzero
          apply (le_div_iff₀ hD0).mpr
          linarith
        have hI1 : I ≠ 1 := by
          intro hh
          subst I
          simp only [map_one, Nat.cast_one] at hI
          linarith
        grind
  unfold exponentialTerm
  calc
    _ = cutoffCoefficient V D I * (1 - V _) *
        IdealEuler.weighted (idealCoeff χ) s I * Complex.exp (-(Ideal.absNorm I : ℝ) / Y) := by ring
    _ = _ := by
      rw [h]
      by_cases hI : I = 1
      · subst I
        simp only [ite_true, map_one, Nat.cast_one, Complex.ofReal_one, mul_one]
        ring
      grind
