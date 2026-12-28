module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalMeasure

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialHighFrequencyTail

open ConcreteTraceCRT EisensteinSchwartzPoisson InverseInitialProfile

local notation "O" => ActualEisensteinCubic.O

theorem physicalKernel_frequency (W₁ W₂) (Φ)
    (Z D m C d v n₁ n₂) (h : O) :
    physicalKernel W₁ W₂ Φ Z D m ![C,d,v,‖eisEmbedding h‖^2,n₁,n₂] =
      (Z^(-D)*Z^m/(d*v*Real.sqrt (n₁*n₂)):ℝ) *
      W₁ (C*v*n₁/Z^D)*W₂ (C*v*n₂/Z^D)*
      paperRadialFourier Φ (Z^m/(d*v^2*n₁*n₂) *‖eisEmbedding h‖^2) := by
  simp [physicalKernel, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem correlated_scale_lower (Y C d v n₁ n₂ L : ℝ)
    (hY : 0<Y) (hC : 0<C) (hd : 0<d) (hv : 0<v)
    (hn₁ : 0<n₁) (hn₂ : 0<n₂) (hL : 0<L)
    (h₁ : C*v*n₁≤L) (h₂ : C*v*n₂≤L) :
    Y*C^2/(d*L^2) ≤ Y/(d*v^2*n₁*n₂) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hL.le) (by positivity)]
