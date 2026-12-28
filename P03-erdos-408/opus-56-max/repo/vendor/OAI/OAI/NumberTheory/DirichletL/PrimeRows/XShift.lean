module

public import OAI.NumberTheory.DirichletL.PrimeRows.XBoundary

public section

namespace OAI

open MeasureTheory Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem first_x_integral_eq {K : ℕ}
    (e eps : ℝ) (he : 0<e) (he' : e<1/1000) (heps : 0<eps)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (eps/2) S)
    (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (η : Character) (u : FreeRow) (W0 W1 : SchwartzMap ℝ ℂ)
    (X Y Z : ℝ) (hZ : 0<Z) (w z : ℂ) (l r : ℝ) (hlr : l≤r)
    (hl : (51/100:ℝ)≤l) (hlβ : HeckeZeroSupremum.beta+8*e≤l)
    (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hlw : 1+eps≤l+w.re) :
    ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z ((l:ℂ)+t*I) w z =
      ∫t : ℝ,continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z ((r:ℂ)+t*I) w z := by
  obtain ⟨B,hB,hbound⟩ := show ∃B : ℝ,0≤B ∧ ∀v∈Set.Icc l r,∀t : ℝ, ‖continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z ((v:ℂ)+t*I) w z‖≤ B*Continuation.polynomialGaussian 2 (t+z.im) by
      obtain ⟨C,hC,hrow⟩ := physicalRow_first_x_growth e (eps/2) he he' S hS hfirst _
        (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) η u w z l r hl hlβ hw hz (by linarith)
      let A := ‖xRowScalar P u W0 W1 X Y w z‖*OAI.SevenEighths.ProbeMellinBoundary.scaleBound Z (l+z.re-1) (r+z.re-1)*
        Real.exp ((|z.re|+r+1)^2)*C
      have hA : 0≤A := by dsimp [A,OAI.SevenEighths.ProbeMellinBoundary.scaleBound];positivity
      refine ⟨A*(2*(3+|z.im|)^2),by positivity,?_⟩
      intro v hv t
      rw [continuedPhysicalRowKernel_x_factor,norm_mul,norm_mul,norm_mul]
      calc
        _ ≤ _ :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (OAI.SevenEighths.ProbeMellinBoundary.cpow_le_scaleBound hZ (v+t*I +z-1)
                (show (v+t*I +z-1).re∈Set.Icc (l+z.re-1) (r+z.re-1) by
                  simpa using And.intro (by grind)
                    (by grind))) (norm_nonneg _)) (show ‖Complex.exp (((v:ℂ)+t*I +z-1)^2)‖≤ Real.exp ((|z.re|+r+1)^2)*Real.exp (- (t+z.im)^2) by
                        have hl : 0<l := (by linarith)
                        rw [Complex.norm_exp,←Real.exp_add]
                        apply Real.exp_le_exp.mpr
                        have hre : ((v+t*I +z-1)^2).re=(v+z.re-1)^2-(t+z.im)^2 := by simp [pow_two]
                        rw [hre]
                        have hvp : 0<v := hl.trans_le hv.1
                        have hh := pow_le_pow_left₀ (abs_nonneg (v+z.re-1)) (show |v+z.re-1|≤|z.re|+r+1 by
                            rw [abs_le]
                            constructor <;> linarith [neg_abs_le z.re,le_abs_self z.re,hv.2]) 2
                        rw [sq_abs] at hh
                        linarith)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (OAI.SevenEighths.ProbeMellinBoundary.scaleBound_pos _ _ _).le))
            (show ‖star ((calibrationForSet S hmax).residueMonoid u.val)* physicalCompensatedRow S hS (Finset.univ.image P) (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) η u ((v:ℂ)+t*I) w z‖≤C*(3+|t|)^2 by
                rw [norm_mul,norm_star]
                apply (mul_le_of_le_one_left (norm_nonneg _)
                  ((calibrationForSet S hmax).residueMonoid_norm_le_one _)).trans
                simpa using hrow ((v:ℂ)+t*I) (by simpa using hv.1) (by simpa using hv.2)) (norm_nonneg _) (by unfold OAI.SevenEighths.ProbeMellinBoundary.scaleBound;positivity)
        _ = A*(3+|t|)^2*Real.exp (- (t+z.im)^2) := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (3+|t|)^2≤2*(3+|z.im|)^2*(1+|t+z.im|^2) by
              have ht : |t|≤|t+z.im|+|z.im| := by
                calc
                  |t|=|(t+z.im)+(-z.im)| := by ring_nf
                  _ ≤ |t+z.im|+|-z.im| := abs_add_le _ _
                  _ = _ := by rw [abs_neg]
              have hq : 0≤|z.im| := abs_nonneg _
              have hb : (3+|t|)^2≤(3+|z.im|+|t+z.im|)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
              have hs := sq_nonneg (3+|z.im| -|t+z.im|)
              have hm : 0≤((3+|z.im|)^2-1)*|t+z.im|^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
              nlinarith) hA) (Real.exp_pos _).le
        _ = _ := by unfold Continuation.polynomialGaussian;ring
  apply Continuation.vertical_integral_eq_of_shifted_polynomial_gaussian_bound
    (fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z) z.im 2 hlr _ hbound
  intro x hx
  apply (continuedPhysicalRowKernel_buffered_differentiableAt_x eps heps S hS hfirst hmax P hPS η u
    W0 W1 X Y Z hZ x w z (hl.trans hx.1) hw hz (by grind) ?_).differentiableWithinAt
  intro hpole
  exact HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt _ (by grind) (by tauto)
