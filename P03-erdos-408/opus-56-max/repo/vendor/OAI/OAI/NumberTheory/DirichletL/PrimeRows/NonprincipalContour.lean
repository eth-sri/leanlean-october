module

public import OAI.NumberTheory.DirichletL.PrimeRows.WeightedTuple
public import OAI.NumberTheory.DirichletL.PrimeRows.PrincipalMask
public import OAI.NumberTheory.DirichletL.PrimeRows.SelectedFirst
public import OAI.NumberTheory.DirichletL.Detector.CompensatedRows

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

lemma calibrated_physicalRow_first_w (eps : ℝ) (heps : 0<eps)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (eps/2) S)
    (hmax : ∀P∈S,P.IsMaximal) (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (hu : u.val≠1) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re) :
    DifferentiableAt ℂ (fun w=>star ((calibrationForSet S hmax).residueMonoid u.val)*
      physicalCompensatedRow S hS T hT η u x w z) w := by
  by_cases hc : (calibrationForSet S hmax).residueMonoid u.val=0
  · simp only [hc,star_zero,zero_mul]
    exact differentiableAt_const _
  · apply DifferentiableAt.const_mul
    unfold physicalCompensatedRow continuedCompensatedRow
    apply DifferentiableAt.mul
    · exact ((HeckeOrigin.continued_differentiableAt _ (Or.inr (calibrated_row_nonprincipal S hS.prime hmax hS.bad u hu hc))).const_mul _).mul_const _
    · apply DifferentiableAt.mul
      · exact (show AnalyticAt ℂ (fun w=>continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z) w by
          have hfirst := (marked_firstTail (eps/2) S hfirst T)
          apply AnalyticAt.mul _ ((show AnalyticOnNhd ℂ (fun w=>unramifiedProduct (markExclusions S T) η u x w z) {w : ℂ | max (-(3/200:ℝ)) (1+ eps/2 -x.re)<w.re} by
              apply OAI.SevenEighths.ProbeEuler.normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hfirst.summable
              · intro P
                by_cases h : P.val.val∣Ideal.span {u.val}
                · simpa only [unramifiedFactor,ite_eq_left h] using
                    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>(1:ℂ)) _)
                · simp only [unramifiedFactor,ite_eq_right h]
                  exact (OAI.SevenEighths.ProbeEuler.unramifiedClosed_first_analytic_w _ _ _ _ _ _
                    (by exact_mod_cast hfirst.norm_four P.val P.property) (OAI.SevenEighths.ProbeEuler.actualAPhase_norm_le_one η _)
                    (idealCoeff_norm_le_one η _) (OAI.CanonicalRowCompletion.idealRowHom_norm u.val _) (by linarith) (by linarith)).mono
                      (Set.subset_univ _)
              · intro P w hw
                have hxw := (lt_of_le_of_lt (le_max_right (-(3/200)) (1+ eps/2 -x.re)) hw)
                exact unramifiedFactor_first_neighborhood_defect η u P.val (hfirst.norm_four P.val P.property)
                  x w z (eps/2) hfirst.positive (by linarith) (by linarith) (lt_of_le_of_lt (le_max_left (-(3/200)) (1+ eps/2 -x.re)) hw).le (by linarith)
              · exact hfirst.half) w (by grind))
          apply Finset.analyticAt_fun_prod
          intro P hP
          exact ((ramifiedCorrection_first_analytic_w η u P.val _
            (by exact_mod_cast (markedSourceExclusions S hS T).tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
            x z (by linarith) (by linarith)).differentiableOn.analyticOnNhd
              isOpen_univ) w (Set.mem_univ w)).differentiableAt
      · apply DifferentiableAt.fun_finsetProd
        intro P hP
        exact (continuedCompensatedLocal_first_differentiable_w η u P.val _
          (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) x z
          (by linarith) (by linarith)) w

def continuedPhysicalRowKernel {K : ℕ} (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (η : Character) (u : FreeRow) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (x w z : ℂ) : ℂ :=
  sourceMellinWeight W0 W1 X Y Z x w z*
    (∏i,(elementNorm (CompletedGauss.primaryGenerator (P i).val):ℂ)^(z-1))*
    frequencyWeight z ⟨u.val,u.property.1⟩*
    (star ((calibrationForSet S hmax).residueMonoid u.val)*
      physicalCompensatedRow S hS (Finset.univ.image P) (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) η u x w z)

theorem continuedPhysicalRowKernel_differentiableAt_w {K : ℕ}
    (eps : ℝ) (heps : 0<eps) (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal)
    (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow) (hu : u.val≠1)
    (W0 W1 : SchwartzMap ℝ ℂ) (a b : ℝ) (ha : 0<a) (hW : Function.support W1⊆Icc a b)
    (X Y Z : ℝ) (hY : 0<Y) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re) :
    DifferentiableAt ℂ (fun w=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z) w := (((show Differentiable ℂ (fun w=>sourceMellinWeight W0 W1 X Y Z x w z) by
        have hm : Differentiable ℂ (mellin W1) := CubicReflectionKernel.compact_source_mellin_differentiable W1 a b ha hW (W1.smooth (⊤))
        unfold sourceMellinWeight
        fun_prop (disch := exact Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))) w).mul_const _ |>.mul_const _).mul
    (calibrated_physicalRow_first_w eps heps S hS hfirst hmax _ _ η u hu x w z hx hw hz hxw)
