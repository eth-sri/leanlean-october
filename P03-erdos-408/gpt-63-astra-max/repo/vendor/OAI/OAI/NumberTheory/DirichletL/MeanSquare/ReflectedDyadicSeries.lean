module

public import OAI.NumberTheory.DirichletL.CubicSieve.DyadicKernel

@[expose] public noncomputable section

namespace OAI.CompletedGauss
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

theorem completed_conductor_norm_bound {ι : Type*} [Fintype ι]
    (I Q : Ideal O) (hI : I≠0) (hQ : Q≠0)
    (P : ι→Ideal O) (hcop : Pairwise fun i j => IsCoprime (P i) <| P j)
    (hpool : ∀i,P i∣I*Q) :
    𝒩 (∏i,P i)≤𝒩 I*𝒩 Q := by
  have hd := Fintype.prod_dvd_of_coprime hcop hpool
  have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero fun hz =>
    mul_ne_zero hI hQ <| Ideal.absNorm_eq_zero_iff.mp hz) <| map_dvd Ideal.absNorm hd
  exact_mod_cast (by simpa using hh)

section
variable (x : ℝ)

def completedShellWindow : ℂ :=
  if -Real.log 2≤x ∧ x≤0 then 1 else 0

theorem completedShellWindow_support (h : completedShellWindow x≠0) :
    |x|≤Real.log 2 := by
  have hx : -Real.log 2≤x ∧ x≤0 := by
    by_contra hn
    exact h <| by simp [completedShellWindow,hn]
  grind

theorem completedShellWindow_norm : ‖completedShellWindow x‖≤1 := by
  unfold completedShellWindow
  split_ifs <;> simp

end

theorem completedShellWindow_log (x U : ℝ) (hx : 0<x) (hU : 0<U)
    (hlo : U/2≤x) (hhi : x≤U) : completedShellWindow (Real.log <| x/U)=1 := by
  apply ite_eq_left
  constructor
  · have hh := Real.strictMonoOn_log.monotoneOn (by norm_num : (1/2:ℝ)∈Set.Ioi 0)
      (show x/U∈Set.Ioi 0 from div_pos hx hU) <| le_div_iff₀ hU |>.mpr <| by linarith
    simpa using hh
  · bound

end OAI.CompletedGauss
