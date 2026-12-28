module

public import OAI.NumberTheory.DirichletL.Detector.FiniteProductBounds
public import OAI.NumberTheory.DirichletL.Hecke.Reciprocal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeFiniteProductX

open CompletedGauss ProbePhysical ProbeEuler ProbeLocal HeckeFamily PrincipalMellinResidues ProbeFiniteProductBounds

local notation "Id" => Ideal ActualEisensteinCubic.O

variable {ι : Type*} (η : Character) (S : Finset Id)

theorem slot_analytic_x (hS : CorrectionTail S)
    (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ)
    (hT : ∀ j ∈ J, ∀ P ∈ T j, P.val ∉ S) (w z)
    (hw : 9/10 ≤ w.re) (hz : 4/25 ≤ z.re) :
    AnalyticOnNhd ℂ (fun x => slotMultiplier η J T b x w z) {x : ℂ | 7/8 < x.re} := by
  apply J.analyticOnNhd_fun_prod
  intro j hj
  apply (T j).analyticOnNhd_fun_sum
  intro P hp
  exact analyticOnNhd_const.mul (by
      have hP := (hT j hj P hp)
      have hQ : 4 ≤ (Ideal.absNorm P.val : ℝ) := by exact_mod_cast hS.norm_four P hP
      have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
      have hc := unramifiedClosed_analytic_x (Ideal.absNorm P.val)
        (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 w z hQ
        (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hz
      apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
      intro x hx
      have hm := show DifferentiableAt ℂ (fun x => idealMarkedClosed η P x w z) x by
          have hQ0 : 0 < (Ideal.absNorm P.val : ℝ) := by linarith
          have hd := open_region_denominators (Ideal.absNorm P.val)
            (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
            (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx.le hz
          have hr := coordR_differentiable (Ideal.absNorm P.val) hQ0
            (actualAPhase η (primaryGenerator P.val)) z
          have hd' := coordD_differentiable (Ideal.absNorm P.val) hQ0 (idealCoeff η P.val) 1
          have hk := coordK_differentiable (Ideal.absNorm P.val) hQ0 (idealCoeff η P.val) w
          unfold idealMarkedClosed markedFactor
          dsimp only
          fun_prop (disch := aesop)
      have hcc : DifferentiableAt ℂ (fun x => idealClosedCorrection η P x w z) x :=
        (hc x hx).differentiableAt
      have hh := correction_ne_zero η S hS P hP x w z hx.le hw hz
      have hd' := coordD_differentiable (Ideal.absNorm P.val) hQ0 (idealCoeff η P.val) 1
      apply DifferentiableAt.differentiableWithinAt
      unfold localMultiplier compensatedReplacement
      dsimp only
      fun_prop (disch := first | assumption | exact (open_region_denominators (Ideal.absNorm P.val)
            (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) 1 x z hQ
            (actualAPhase_norm_le_one η _) (idealCoeff_norm_le_one η _) (by simp) hx.le hz).2.2 | exact Or.inl (by exact_mod_cast hQ0.ne')))

variable (hS : ∀ P ∈ S, Prime P) (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (x w z : ℂ)

def continuedSourceMultiplier  :=
  X ^(1/2-z) * Z ^(x+z-1) * Y ^(w-1) *
    Complex.exp ((x+z-1)^2) *
    mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z * mellin W1 w *
      HeckeReciprocal.reciprocal (η.excludePrimes S hS) x *
      globalClosedCorrection η S x w z * slotMultiplier η J T b x w z

theorem continued_source_eq_raw
    (hx0 : x≠0) (hx1 : x≠1) :
    continuedSourceMultiplier η S hS J T b W0 W1 X Y Z x w z =
      sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS) x
        (globalClosedCorrection η S x) (slotMultiplier η J T b x) w z := by
  simp only [continuedSourceMultiplier,sourceMultiplier,
    HeckeReciprocal.reciprocal_eq_inv _ hx0 hx1,div_eq_mul_inv]
