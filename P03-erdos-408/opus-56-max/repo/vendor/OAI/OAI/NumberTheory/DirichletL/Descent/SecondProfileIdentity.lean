module

public import OAI.NumberTheory.DirichletL.Descent.FullProfile
public import OAI.NumberTheory.DirichletL.Descent.Canonical

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open EisensteinSchwartzPoisson

open scoped SchwartzMap

noncomputable section

variable (W₁ W₂ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ))

section
variable (V : Fin 6 → ℝ → ℂ) (R : ℝ) (q : Fin 6 → ℝ)

def secondNormProfile  :=
  (∏ i, V i (Real.log (q i))) * W₁ (q 0*q 2*q 4) * W₂ (q 0*q 2*q 5) *
    paperRadialFourier Φ (R*q 3/(q 1* q 2 ^2*q 4*q 5)) /
      (q 1 * q 2 * Real.sqrt (q 4) * Real.sqrt (q 5))

lemma secondPoissonProfile_log (hq : ∀ i, 0 < q i) :
    secondPoissonProfile W₁ W₂ Φ V R (fun i => Real.log (q i)) =
      secondNormProfile W₁ W₂ Φ V R q := by
  unfold secondPoissonProfile secondNormProfile
  rw [show ∑ i, secondLeftSlope i * Real.log (q i) = Real.log (q 0)+Real.log (q 2)+Real.log (q 4) by
      simp [Fin.sum_univ_succ,secondLeftSlope]
      ring,show ∑ i, secondRightSlope i * Real.log (q i) = Real.log (q 0)+Real.log (q 2)+Real.log (q 5) by
      simp [Fin.sum_univ_succ,secondRightSlope]
      ring,show ∑ i, secondKernelSlope i * Real.log (q i) = Real.log (q 3) - (Real.log (q 1)+Real.log (q 2)+Real.log (q 2)+Real.log (q 4)+Real.log (q 5)) by
      simp [Fin.sum_univ_succ,secondKernelSlope]
      ring]
  simp only [Real.exp_add,Real.exp_sub,Real.exp_log (hq _)]
  rw [show R * (q 3/(q 1*q 2*q 2*q 4*q 5)) = R*q 3/(q 1* q 2 ^2*q 4*q 5) by ring]
  simp only [Fin.prod_univ_succ,secondRootWindows,inverseNormWindow,inverseRootWindow,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.isValue,Real.exp_log (hq _),Fin.prod_univ_zero,mul_one]
  grind

end

theorem secondNormProfile_nominal
    (G₀ E₀ V₀ K₀ X₀ Y)
    (_hG : 0 < G₀) (hE : 0 < E₀) (hV : 0 < V₀) (hK : 0 < K₀) (hX : 0 < X₀)
    (q) (hq : ∀ i, 0 < q i) :
    secondNormProfile (fun x => W₁ (x/(G₀*V₀*X₀)))
      (fun x => W₂ (x/(G₀*V₀*X₀))) Φ (fun _ _ => 1) Y q =
      ((E₀*V₀*X₀ : ℝ):ℂ)⁻¹ *
        secondNormProfile W₁ W₂ Φ (fun _ _ => 1)
          (Y*K₀/(E₀*V₀^2*X₀^2))
          ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] := by
  have hleft : q 0/G₀ *(q 2/V₀)*(q 4/X₀) = q 0*q 2*q 4/(G₀*V₀*X₀) := by ring
  have hright : q 0/G₀ *(q 2/V₀)*(q 5/X₀) = q 0*q 2*q 5/(G₀*V₀*X₀) := by ring
  have harg : Y*K₀/(E₀*V₀^2*X₀^2) *(q 3/K₀)/
      (q 1/E₀ *(q 2/V₀)^2*(q 4/X₀)*(q 5/X₀)) =
      Y*q 3/(q 1* q 2 ^2*q 4*q 5) := by
    field_simp
  have hc0 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (0:Fin 6) = q 0/G₀ := rfl
  have hc1 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (1:Fin 6) = q 1/E₀ := rfl
  have hc2 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (2:Fin 6) = q 2/V₀ := rfl
  have hc3 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (3:Fin 6) = q 3/K₀ := rfl
  have hc4 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (4:Fin 6) = q 4/X₀ := rfl
  have hc5 : ![q 0/G₀,q 1/E₀,q 2/V₀,q 3/K₀,q 4/X₀,q 5/X₀] (5:Fin 6) = q 5/X₀ := rfl
  unfold secondNormProfile
  simp only [Finset.prod_const_one,one_mul,hc0,hc1,hc2,hc3,hc4,hc5]
  rw [hleft,hright,harg, show (↑(q 1/E₀):ℂ)*↑(q 2/V₀)*↑(Real.sqrt (q 4/X₀))*↑(Real.sqrt (q 5/X₀)) =
      (↑(q 1/E₀):ℂ)*↑(q 2/V₀)*(↑(Real.sqrt (q 4/X₀))*↑(Real.sqrt (q 5/X₀))) from by ring,
    show (Real.sqrt (q 4/X₀):ℂ)*(Real.sqrt (q 5/X₀):ℂ) = (Real.sqrt (q 4):ℂ)*(Real.sqrt (q 5):ℂ)/(X₀:ℂ) by exact_mod_cast by rw [Real.sqrt_div (hq 4).le,Real.sqrt_div (hq 5).le, div_mul_div_comm, ← pow_two, Real.sq_sqrt hX.le]]
  have hEc : (E₀:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have hVc : (V₀:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hXc : (X₀:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  push_cast
  grind
