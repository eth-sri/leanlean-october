module

public import OAI.NumberTheory.DirichletL.Reflection.CommonMeasure
public import OAI.NumberTheory.DirichletL.Inversion.TerminalWidths
public import OAI.NumberTheory.DirichletL.Inversion.KernelSourceUniform

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedNormalization

open InverseTerminalWidths

noncomputable section

def outsideScalar (Z v ell el S₀ B₀ Td : ℝ)  :=
  Z ^ (-v/2-ell-el/3-(S₀+B₀)/2) *
    InverseKernelSourceUniform.smallScalar (Z ^ (v+3*ell+el-Td))

section
variable {Z : ℝ} (hZ : 1 ≤ Z)
include hZ

theorem smallScalar_rpow (d : ℝ) :
    InverseKernelSourceUniform.smallScalar (Z ^ (-d)) = Z ^ (-max 0 d/4) := by
  unfold InverseKernelSourceUniform.smallScalar
  rw [← Real.rpow_mul (lt_of_lt_of_le zero_lt_one hZ).le]
  by_cases hd : 0 ≤ d
  · rw [max_eq_right hd, min_eq_right]
    · ring
    · calc
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
        _ = 1 := Real.rpow_zero _
  · rw [max_eq_left (le_of_not_ge hd), neg_zero, zero_div, Real.rpow_zero, min_eq_left]
    calc
      1 = _ := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hZ (by linarith)

theorem outsideScalar_square (v ell el S₀ B₀ Td) :
    outsideScalar Z v ell el S₀ B₀ Td ^ 2 =
      Z ^ (-v-2*ell-2*el/3-S₀-B₀-max 0 (Td-v-3*ell-el)/2) := by
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  unfold outsideScalar
  rw [show v+3*ell+el-Td = -(Td-v-3*ell-el) by ring, smallScalar_rpow hZ,
    ← Real.rpow_add hZ0, ← Real.rpow_mul_natCast hZ0.le]
  congr 1
  ring

end

theorem reflected_exponent_identity (H v ell el S₀ B₀ Td za ε) :
    -v-2*ell-2*el/3-S₀-B₀-max 0 (Td-v-3*ell-el)/2 +
      (H+v+ell+za)*ε + max H (v+ell) + ell + (v+za-hybridSaving v za) =
    reflectedExponent 0 H S₀ B₀ za v ell el Td + ε*(H+v+ell+za) := by
  unfold reflectedExponent
  ring

theorem normalized_hybrid_shape {Z } (hZ : 1 ≤ Z)
    (H v ell el S₀ B₀ Td za ε) :
    outsideScalar Z v ell el S₀ B₀ Td ^2 *
      ((Z^H*Z^v*Z^ell*Z^za)^ε * (Z^H+Z^v*Z^ell)*Z^ell*
        (Z^v+Z^za+(Z^v*Z^za)^(2/3:ℝ))) ≤
      6*Z^(reflectedExponent 0 H S₀ B₀ za v ell el Td + ε*(H+v+ell+za)) := by
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul (show Z^H + Z^v*Z^ell ≤ 2*Z^ max H (v+ell) by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hZ)]
      linarith [Real.rpow_le_rpow_of_exponent_le hZ (le_max_left H (v+ell)), Real.rpow_le_rpow_of_exponent_le hZ (le_max_right H (v+ell))]) (show Z^v + Z^za + (Z^v*Z^za)^(2/3:ℝ) ≤ 3*Z^(v+za-hybridSaving v za) by
      have hZ0 := lt_of_lt_of_le zero_lt_one hZ
      have hv : hybridSaving v za ≤ v := min_le_left _ _
      have hz : hybridSaving v za ≤ za := (min_le_right _ _).trans (min_le_left _ _)
      have ht : hybridSaving v za ≤ (v+za)/3 := (min_le_right _ _).trans (min_le_right _ _)
      rw [← Real.rpow_add hZ0, ← Real.rpow_mul hZ0.le]
      have h1 := Real.rpow_le_rpow_of_exponent_le hZ (show v ≤ v+za-hybridSaving v za by linarith)
      have h2 := Real.rpow_le_rpow_of_exponent_le hZ (show za ≤ v+za-hybridSaving v za by linarith)
      have h3 := Real.rpow_le_rpow_of_exponent_le hZ (show (v+za)*(2/3) ≤ v+za-hybridSaving v za by linarith)
      linarith)
        (by positivity) (by positivity))
    (show 0 ≤ outsideScalar Z v ell el S₀ B₀ Td ^2 *
      (Z^H*Z^v*Z^ell*Z^za)^ε * Z^ell by positivity)
  calc
    _ ≤ outsideScalar Z v ell el S₀ B₀ Td ^2 *
        (Z^H*Z^v*Z^ell*Z^za)^ε * Z^ell *
        (2*Z^ max H (v+ell) *(3*Z^(v+za-hybridSaving v za))) := by
      grind
    _ = 6*Z^(reflectedExponent 0 H S₀ B₀ za v ell el Td + ε*(H+v+ell+za)) := by
      rw [outsideScalar_square hZ,show (Z^H*Z^v*Z^ell*Z^za)^ε = Z^((H+v+ell+za)*ε) by
          rw [← Real.rpow_add hZ0,← Real.rpow_add hZ0,← Real.rpow_add hZ0,
            ← Real.rpow_mul hZ0.le]]
      calc
        _ = 6*(Z^(-v-2*ell-2*el/3-S₀-B₀-max 0 (Td-v-3*ell-el)/2) *
          Z^((H+v+ell+za)*ε) * Z^ max H (v+ell) * Z^ell *
          Z^(v+za-hybridSaving v za)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hZ0,← Real.rpow_add hZ0,← Real.rpow_add hZ0,
            ← Real.rpow_add hZ0,reflected_exponent_identity]
