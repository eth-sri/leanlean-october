module

public import OAI.NumberTheory.DirichletL.Inversion.WholePriorityRetainedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic RayFourExpansion InverseFirstPriorityParents InverseWholePriorityRetainedSource

local notation "O"=>ActualEisensteinCubic.O

variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ] {Jo:ℕ}

variable (p:ι→O)[∀i,(Ideal.span {p i}).IsMaximal]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

variable (negative : Bool) (Ψ : O→*ℂ) (m : O) (ray : RayCharacter×RayCharacter) (core : FirstCoreIndex) (w : Source ι Jo→ℂ)

def globalPriorityOuter(x) :=
  w x* priorityOuter p hg x.cube negative Ψ m (fun _=>1) ray core x.quotientSupport

variable (J : Finset σ) (a : σ→ι→ℂ)

section
variable (x : MarkedSecondSource ι (Jo+(J.card+J.card)) 0)

def globalPriorityWeight :=
  coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) (secondParentOf x)

def normalizedGlobalPriorityWeight :=
  globalPriorityWeight p hg negative Ψ m ray core w J a x/ coefficientBound

end

omit [DecidableEq σ] in
theorem globalPriority_sum_normalized
    (source)
    (H:MarkedSecondSource ι (Jo+(J.card+J.card)) 0→ℂ):
    ∑x∈source,globalPriorityWeight p hg negative Ψ m ray core w J a x*H x =
      (coefficientBound:ℂ)*∑x∈source,normalizedGlobalPriorityWeight p hg negative Ψ m ray core w J a x*H x :=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  unfold normalizedGlobalPriorityWeight
  have hn:(coefficientBound:ℂ)≠0:=by exact_mod_cast coefficientBound_pos.ne'
  field_simp
