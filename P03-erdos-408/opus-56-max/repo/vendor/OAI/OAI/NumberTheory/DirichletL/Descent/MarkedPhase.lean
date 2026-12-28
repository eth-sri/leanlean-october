module

public import OAI.NumberTheory.DirichletL.Descent.ReflectedDual

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CubicEisenstein LocalReflectionBrackets

open scoped Classical

noncomputable section

noncomputable local instance markedPhaseFintype (P : Ideal Eis) [P.IsMaximal] :
    Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

def markedActiveExponent (S : Finset ι) (j : ι → ℕ) (i)  := if i ∈ S then 0 else j i

theorem mixedActiveBracket_eq_signed [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (S) (D : ControlledStratumArithmetic p N a0 c0 mode)
    (i) (x) :
    mixedActiveBracket hp hg j S D i x = (if i ∈ S then (-1 : ℂ) else 1) *
      (((actualSextic (Ideal.span {p i}) (hg i))⁻¹ ^ 2) (D.sigma i) *
        phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i))
          (markedActiveExponent S j i) (D.epsilon i) *
        bracket (actualSextic (Ideal.span {p i}) (hg i)) (markedActiveExponent S j i)
          (Ideal.Quotient.mk _ x)) := by
  by_cases hi : i ∈ S
  · simp only [mixedActiveBracket, markedActiveExponent, hi,
      phase, bracket, show 0 ≠ 4 by decide, ↓reduceIte, inv_pow, map_mul]
    ring
  · simp only [mixedActiveBracket, markedActiveExponent, hi, ite_false, one_mul]

variable [∀ i, (Ideal.span {p i}).IsMaximal]

theorem mixedActiveBracket_product
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (S) (D : ControlledStratumArithmetic p N a0 c0 mode) (x) :
    ∏ i, mixedActiveBracket hp hg j S D i x =
      (-1 : ℂ) ^ S.card * D.bracketProduct hp hg (markedActiveExponent S j) x := by
  simp_rw [mixedActiveBracket_eq_signed]
  rw [Finset.prod_mul_distrib, show (∏ i : ι, if i ∈ S then (-1 : ℂ) else 1) = (-1) ^ S.card by simp]
  rfl

theorem mixed_model_coefficient
    (D : ControlledStratumArithmetic p N a0 c0 mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 mode))
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (S) (u) (m) (I J) :
    s.amplitude u m I J *
      (star D.fixedFactor * ShortDraftCusp.A4BadPhase c0 hc0
        (D.matrix (fun _ => 1) 1 1) D.U (s.modelDualNumerator u m I J)) *
      ∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m I J) =
    (-1 : ℂ) ^ S.card * D.modelRowPhase s hp hg (markedActiveExponent S j) u m *
      ∑ e : ι → Fin 3,
        fixedCuspArrayWithPhase s.index u
          (s.reflectionStaticPhase c0 hc0
            (Ideal.Quotient.mk _ (- D.matrix (fun _ => 1) 1 1 * D.U))
            (s.modelDualNumerator u) u) m I J *
        reflectedBranch (fun i => Ideal.span {p i}) hg (markedActiveExponent S j) e
          (primaryGenerator I) (primaryGenerator J) := by
  rw [mixedActiveBracket_product]
  calc
    _ = _ := by ring
    _ = _ :=
      (congrArg ((-1) ^ S.card * ·)
        (D.model_coefficient s hp hc0 hg (markedActiveExponent S j) u m I J)).trans
          (mul_assoc _ _ _).symm
