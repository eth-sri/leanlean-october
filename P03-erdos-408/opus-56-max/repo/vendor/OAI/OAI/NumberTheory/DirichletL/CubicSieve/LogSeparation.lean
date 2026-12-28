module

public import OAI.NumberTheory.DirichletL.RowCompletion.SupportBounds
public import OAI.NumberTheory.DirichletL.CubicSieve.ReopeningSeparation

@[expose] public noncomputable section

namespace OAI

open NumberField

open scoped Classical

namespace CanonicalCubeSeparation

open JointLogSeparation

lemma cube_log_bin (B n) (hB : 0 < B) (hn : B ≤ n)
    (hn' : n ≤ Real.exp 1 * B) : Real.log (n/B) ∈ Set.Icc 0 1 := by
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ hB).mpr (by simpa using hn))
  · have := Real.log_le_log (div_pos (lt_of_lt_of_le hB hn) hB) ((div_le_iff₀ hB).mpr hn')
    simpa  using this

lemma cube_half_normalization_complex (B ell n) (hB : 0 < B) (hell : 0 < ell)
    (hn : 0 < n) :
    (Real.sqrt (B^3*ell) : ℂ)⁻¹ * Real.sqrt n =
      ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * Real.exp (Real.log (n/B)/2) := by
  exact_mod_cast by
      have hb0 := (Real.sqrt_pos.mpr hB).ne'
      have he0 := (Real.sqrt_pos.mpr hell).ne'
      have hs : Real.sqrt (B^3*ell) = B*Real.sqrt B*Real.sqrt ell := by
        rw [show B^3*ell=B^2*(B*ell) by ring,
          Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, Real.sqrt_mul hB.le]
        ring
      have hnexp : Real.exp (Real.log (n/B)/2) = Real.sqrt n/Real.sqrt B := by
        rw [← sqrt_exp_half, Real.exp_log (div_pos hn hB), Real.sqrt_div hn.le]
      grind

def separatedCubeCoefficient {κ : Type*} (β : κ → ℂ) (n : κ → ℝ)
    (B ξ) (v)  := β v * cubeFrequencyFactor (Real.log (n v/B)) ξ

end CanonicalCubeSeparation

namespace CanonicalRowCompletion

section

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

theorem cubeWeight_zero_of_prime_mask (Ψ) (m f z) {P B : Ideal ActualEisensteinCubic.O}
    (hP : Prime P) (hPB : P∣B) (hm : m∈P) :
    cubeWeight (rowTwist Ψ m f z) B = 0 :=
  by
      have h := (show rowTwist Ψ m f z (primaryGenerator B) = 0 by
          by_cases hg : primaryGenerator B=0
          · rw [hg]
            change Ψ 0 * idealRowHom _ (Ideal.span {0}) = 0
            rw [Ideal.span_singleton_zero]
            change Ψ 0 * idealRowHom _ 0 = 0
            grind
          · change Ψ _ * idealRowHom _ (Ideal.span {primaryGenerator B}) = 0
            rw [(primaryGenerator_spec B hg).1,idealRowHom_zero_of_dvd _ hP hPB (by
                exact P.mul_mem_right z (P.mul_mem_right (f^4) (by
                    rw [show m^6=m^5*m by ring]
                    exact P.mul_mem_left (m^5) hm))),mul_zero])
      change _ * (OAI.CanonicalRowCompletion.rowTwist Ψ m f z) _ ^ 3 / _ = 0
      grind

open CompletedGauss hiding O

open ConcretePrimeRowBridge hiding O

open CanonicalQuadraticSieve hiding O

end

open CompletedGauss hiding O

def cubePhase (Ψ : ActualEisensteinCubic.O →* ℂ) (B : Ideal ActualEisensteinCubic.O)  :=
  Ideal.absNorm B *cubeWeight Ψ B

def reopenedCubeCoefficient (H₀) (Ψ) (B : Ideal ActualEisensteinCubic.O)  :=
  largeCubeCoefficient H₀ B * cubePhase Ψ B
