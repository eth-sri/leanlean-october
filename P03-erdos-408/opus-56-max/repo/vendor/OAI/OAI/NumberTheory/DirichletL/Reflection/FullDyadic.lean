module

public import OAI.NumberTheory.DirichletL.Reflection.FullRaw

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss CompletedDyadic

noncomputable section

variable {ι : Type*} [Fintype ι] {N a c : Eis} {mode : Bool}

def literalDyadicBlock (G : PrimeFamily ι)
    (D : ControlledStratumArithmetic G.generator N a c mode)
    (s) (hc : c≠0)
    (j) (S) (W) (X) (u) (i : ℕ×ℕ×ℕ)  :=
  ∑ n : dualIdealDyad i.2.2, ∑ b : dualIdealDyad i.2.1,
    literalRawSeries G D s hc j S W X
      (u,i.1,⟨n.val,((mem_dualIdealDyad _ _).mp n.property).1⟩,
        ⟨b.val,((mem_dualIdealDyad _ _).mp b.property).1⟩)

lemma dyadic_kernel_argument_lower (scale rho q) (hs : 0≤scale)
    (hr : 0≤rho) (hq : 0≤q) (i : ℕ×ℕ×ℕ)
    (n : dualIdealDyad i.2.2) (b : dualIdealDyad i.2.1) :
    scale* ramifiedScale rho q i.1 ^3*(2:ℝ)^i.2.2*((2:ℝ)^i.2.1)^3/16 ≤
      scale* ramifiedScale rho q i.1 ^3*(Ideal.absNorm n.val:ℝ)*(Ideal.absNorm b.val:ℝ)^3 := by
  have hp : 0≤scale* ramifiedScale rho q i.1 ^3 := by
    unfold ramifiedScale
    positivity
  nlinarith [mul_le_mul ((dualIdealDyad_bounds _ _ n.property).2.1) (pow_le_pow_left₀ (by positivity) ((dualIdealDyad_bounds _ _ b.property).2.1) 3) (by positivity) (Nat.cast_nonneg (Ideal.absNorm n.val))]
