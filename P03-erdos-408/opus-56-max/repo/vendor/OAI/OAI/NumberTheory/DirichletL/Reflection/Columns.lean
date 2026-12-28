module

public import OAI.NumberTheory.DirichletL.Reflection.Actual

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {ι φ σ : Type*} [Fintype ι] [Fintype φ] [Fintype σ]

variable {p : ι → Eis} {N a c : Eis} {mode : Bool}

section
variable (D : ControlledStratumArithmetic p N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c ≠ 0) (u : Eisˣ) (m : ℕ) (n b : Ideal Eis)

def actualCuspColumn  :=
  fixedCuspArrayWithPhase s.index u
    (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ (- D.matrix (fun _ => 1) 1 1 *D.U))
      (s.modelDualNumerator u) u) m n b

lemma actualCuspColumn_norm_le_one : ‖actualCuspColumn D s hc u m n b‖ ≤ 1 :=
  fixedCuspArrayWithPhase_norm_le_one s.index u _
    (s.reflectionStaticPhase_norm_le_one c hc _ _ u) m n b

end

variable (F : PrimeFamily φ)

section
variable (jF : φ → ℕ) (e : φ → Fin 3)

def frozenBranchColumn
    (A : Ideal Eis → Ideal Eis → ℂ) (n b)  :=
  A n b * reflectedBranch (fun i => Ideal.span {F.generator i}) F.generator_good jF e
    (primaryGenerator n) (primaryGenerator b)

def frozenExtracted (v : Fin 3) : Ideal Eis :=
  reflectionExtractedDivisor (fun i => Ideal.span {F.generator i}) jF e v

def frozenBranchScale  :=
  Real.sqrt (Ideal.absNorm (frozenExtracted F jF e 1))*
    Real.sqrt (Ideal.absNorm (frozenExtracted F jF e 2))/
    Real.sqrt (Ideal.absNorm (frozenExtracted F jF e 0))

end

theorem sourceColumn_eq_sum_frozenBranches (K : Ideal Eis) (hK : Admissible K)
    (S) (jF : φ → ℕ)
    (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c ≠ 0)
    (u) (m) (n b) :
    sourceColumn D s hc (F.reflected K hK S).generator_good (reflectedExponent jF)
      (frozenIndices φ (PrimeIndex K) σ) u m n b =
      ∑ e : φ → Fin 3, frozenBranchColumn F jF e (actualCuspColumn D s hc u m) n b := by
  classical
  let : DecidableEq (φ ⊕ PrimeIndex K ⊕ σ) := Classical.decEq _
  unfold sourceColumn frozenIndices
  rw [Finset.prod_image Sum.inl_injective.injOn]
  exact (congrArg (actualCuspColumn D s hc u m n b * ·)
    (prod_bracket_eq_full_branches (fun i => Ideal.span {F.generator i}) F.generator_good
      jF (primaryGenerator n) (primaryGenerator b))).trans (Finset.mul_sum _ _ _)
