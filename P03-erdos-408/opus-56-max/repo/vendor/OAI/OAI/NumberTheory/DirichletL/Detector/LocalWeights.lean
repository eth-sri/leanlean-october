module

public import OAI.NumberTheory.DirichletL.Detector.PrimeConstants
public import OAI.NumberTheory.DirichletL.Detector.PhasePowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

section
variable (C omega : ℂ)

def localCubePhase (e l k)  :=
  C^l * omega^((e+3*l)*k+e*l+l.choose 2)

theorem localCubePhase_even (hC : C^2=omega) (ho : omega^2=1)
    (e r k) : localCubePhase C omega e (2*r) k = omega^(e*k) := by
  unfold localCubePhase
  rw [pow_mul C 2 r, hC, ← pow_add, show r+((e+3*(2*r))*k+e*(2*r)+(2*r).choose 2) = e*k+2*(3*r*k+e*r+r*r) by
      nlinarith [show r + (2*r).choose 2 = 2*r*r by
          rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
          cases r with
          | zero => simp
          | succ r =>
            grind], pow_add, pow_mul omega 2, ho, one_pow, mul_one]

end

section
variable (Q eta a G1 C omega X W V : ℂ)

def weightedScalar (scalar) (e l k m)  :=
  (-eta*X/G1)^e * (a*X^3/Q)^l * localCubePhase C omega e l k * scalar * W^k * V^m

lemma weightedScalar_zero (e l k m) :
    weightedScalar Q eta a G1 C omega X W V 0 e l k m = 0 := by
  simp [weightedScalar]

end

def evenRatio (Q a X V : ℂ)  := a^2*Q^4*X^6*V
