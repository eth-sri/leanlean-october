module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

/-! The gate set, evaluation and operation costs are those of the frozen
model. Only the square exponent is needed here. -/

namespace OAI.MatrixMultiplication.Arithmetic

inductive Gate (F Input Register : Type*) where
  | constant (c : F)
  | input (i : Input)
  | add (i j : Register)
  | sub (i j : Register)
  | mul (i j : Register)

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

abbrev MatrixInput (a b c : ℕ) := (Fin a × Fin b) ⊕ (Fin b × Fin c)

structure MatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : Program F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

variable {F Input Register : Type*}

namespace Gate

def eval [Ring F] (inputs : Input → F) (registers : Register → F) :
    Gate F Input Register → F
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

def cost : Gate F Input Register → ℕ
  | .constant _ | .input _ => 0
  | .add .. | .sub .. | .mul .. => 1

end Gate

namespace Program

def eval [Ring F] : {r : ℕ} → Program F Input r → (Input → F) → Fin r → F
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

def matrixInputs {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    MatrixInput a b c → F
  | .inl (i, j) => A i j
  | .inr (j, k) => B j k

namespace MatrixAlgorithm

variable [Ring F] {a b c : ℕ} (P : MatrixAlgorithm F a b c)

def eval
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    Matrix (Fin a) (Fin c) F :=
  fun i k => P.program.eval (matrixInputs A B) (P.output i k)

def Correct : Prop := ∀ A B, P.eval A B = A * B

def cost : ℕ := P.program.cost

end MatrixAlgorithm

variable (F) [Ring F]

/-- Positive slack, one uniform constant, and a correct program at every size. -/
def AdmissibleExponent (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm F n n n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

def omega : ℝ := sInf {τ : ℝ | AdmissibleExponent F τ}

end OAI.MatrixMultiplication.Arithmetic
