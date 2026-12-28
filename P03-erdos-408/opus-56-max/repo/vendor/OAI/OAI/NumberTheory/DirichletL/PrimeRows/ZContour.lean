module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonprincipalContour

public section

namespace OAI

open Set

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

lemma physicalCompensatedRow_first_z (eps : ℝ) (heps : 0<eps)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (eps/2) S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow)
    (x w z : ℂ) (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re) :
    DifferentiableAt ℂ (fun z=>physicalCompensatedRow S hS T hT η u x w z) z := by
  unfold physicalCompensatedRow continuedCompensatedRow
  apply DifferentiableAt.mul
  · exact (((LFunction_differentiableAt (fixedSourcePrincipal S hS.prime) (by
      intro h
      have hh:=congrArg Complex.re h
      norm_num [Complex.mul_re] at hh
      linarith) (Or.inl (by
      intro h
      have hh:=congrArg Complex.re h
      norm_num [Complex.mul_re] at hh
      linarith))).comp z
      (differentiableAt_id.const_mul 6)).mul_const _).mul_const _
  · apply DifferentiableAt.mul
    · exact (show AnalyticAt ℂ (fun z=>continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z) z by
        apply AnalyticAt.mul _ ((unramifiedProduct_first_neighborhood_analytic_z (eps/2) (markExclusions S T) (marked_firstTail (eps/2) S hfirst T)
          η u x w (by linarith) (by linarith) (by linarith)) z (by grind))
        apply Finset.analyticAt_fun_prod
        intro P hP
        exact (ramifiedCorrection_first_analytic_z η u P.val _
          (by exact_mod_cast (markedSourceExclusions S hS T).tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
          x w (by linarith)) z (by grind)).differentiableAt
    · apply DifferentiableAt.fun_finsetProd
      intro P hP
      exact continuedCompensatedLocal_first_differentiableAt_z η u P.val _
        (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) x w z (by linarith) (by linarith)

theorem continuedPhysicalRowKernel_differentiableAt_z {K : ℕ}
    (eps : ℝ) (heps : 0<eps) (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal)
    (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (hX : 0<X) (hZ : 0<Z) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re) :
    DifferentiableAt ℂ (fun z=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z) z := (((show DifferentiableAt ℂ (fun z=>sourceMellinWeight W0 W1 X Y Z x w z) z by
        have hz : 0<z.re := (by linarith)
        have hxc : (X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hX.ne'
        have hzc : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hZ.ne'
        have hm := (ProbeRadialMellin.radial_mellin_analytic W0 z hz).differentiableAt
        unfold sourceMellinWeight
        fun_prop (disch := grind)).mul ((show Differentiable ℂ (fun z : ℂ=>∏i,(elementNorm (CompletedGauss.primaryGenerator (P i).val):ℂ)^(z-1)) by
      apply Differentiable.fun_finsetProd
      intro i hi
      exact (differentiable_id.sub_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (elementNorm_pos _ ((supported_primeGenerator_prime (P i) (outside_prime_supported S hS.bad (P i) (hPS i))).ne_zero)).ne'))) z)).mul ((differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (elementNorm_pos _ u.property.1).ne'))) z)).mul
    ((physicalCompensatedRow_first_z eps heps S hS hfirst _ _ η u x w z hx hw hz hxw).const_mul _)
