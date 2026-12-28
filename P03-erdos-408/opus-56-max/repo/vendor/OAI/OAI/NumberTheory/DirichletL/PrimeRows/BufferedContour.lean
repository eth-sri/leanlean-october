module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonprincipalContour

public section

namespace OAI

open Set Complex

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

lemma reciprocal_differentiableAt_of_nonzero (χ) (s) (h0 : s≠0)
    (hnz : ¬(χ.residue=1 ∧ s=1) → LFunction χ s≠0) :
    DifferentiableAt ℂ (HeckeReciprocal.reciprocal χ) s := by
  by_cases hχ : χ.residue=1
  · rw [show HeckeReciprocal.reciprocal χ= fun z=>(z-1)/HeckeReciprocal.regularizedL χ z by
        funext z
        simp only [HeckeReciprocal.reciprocal,ite_eq_left hχ]]
    exact (differentiableAt_id.sub_const 1).div
      (HeckeReciprocal.regularizedL_differentiableAt χ h0) (by
          by_cases hs : s=1
          · subst s
            exact HeckeReciprocal.regularizedL_ne_zero_at_one χ hχ
          · rw [HeckeReciprocal.regularizedL_eq χ h0 hs]
            grind)
  · rw [show HeckeReciprocal.reciprocal χ= fun z=>(LFunction χ z)⁻¹ by
        funext z
        simp only [HeckeReciprocal.reciprocal,ite_eq_right hχ]]
    exact (LFunction_differentiableAt χ h0 (Or.inr hχ)).inv (hnz (by grind))

theorem physicalCompensatedRow_buffered_differentiableAt_x
    (eps : ℝ) (heps : 0<eps) (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re)
    (hnz : ¬(((targetRow η u).excludePrimes S hS.prime).residue=1 ∧ x=1) →
      LFunction ((targetRow η u).excludePrimes S hS.prime) x≠0) :
    DifferentiableAt ℂ (fun x=>physicalCompensatedRow S hS T hT η u x w z) x := by
  unfold physicalCompensatedRow continuedCompensatedRow
  apply DifferentiableAt.mul
  · exact (reciprocal_differentiableAt_of_nonzero _ x (by
      intro h
      norm_num [h] at hx) hnz).const_mul _
  · apply DifferentiableAt.mul
    · exact (show AnalyticAt ℂ (fun x=>continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z) x by
        have hfirst := (marked_firstTail (eps/2) S hfirst T)
        apply AnalyticAt.mul _ ((show AnalyticOnNhd ℂ (fun x=>unramifiedProduct (markExclusions S T) η u x w z) {x : ℂ | max (101/200:ℝ) (1+ eps/2 -w.re)<x.re} by
            apply OAI.SevenEighths.ProbeEuler.normalProduct_analytic _ _ _ (Complex.isOpen_re_gt _) hfirst.summable
            · intro P
              by_cases h : P.val.val∣Ideal.span {u.val}
              · simpa only [unramifiedFactor,ite_eq_left h] using
                  (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>(1:ℂ)) _)
              · simp only [unramifiedFactor,ite_eq_right h]
                apply (OAI.SevenEighths.ProbeEuler.unramifiedClosed_first_analytic_x _ _ _ _ _ _
                  (by exact_mod_cast hfirst.norm_four P.val P.property) (OAI.SevenEighths.ProbeEuler.actualAPhase_norm_le_one η _)
                  (idealCoeff_norm_le_one η _) (OAI.CanonicalRowCompletion.idealRowHom_norm u.val _) (by linarith)).mono
                intro x hx
                grind
            · intro P x hx
              have hxw := (lt_of_le_of_lt (le_max_right (101/200) (1+ eps/2 -w.re)) hx)
              exact unramifiedFactor_first_neighborhood_defect η u P.val (hfirst.norm_four P.val P.property)
                x w z (eps/2) hfirst.positive (lt_of_le_of_lt (le_max_left (101/200) (1+ eps/2 -w.re)) hx).le (by linarith) (by linarith) (by linarith)
            · exact hfirst.half) x (by grind))
        apply Finset.analyticAt_fun_prod
        intro P hP
        exact (ramifiedCorrection_first_analytic_x η u P.val _
          (by exact_mod_cast (markedSourceExclusions S hS T).tail.norm_four P.val (Finset.mem_filter.mp P.property).2)
          w z (by linarith)) x (by grind)).differentiableAt
    · apply DifferentiableAt.fun_finsetProd
      intro P hP
      exact continuedCompensatedLocal_first_differentiableAt_x η u P.val _
        (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) x w z (by linarith) (by linarith)

theorem continuedPhysicalRowKernel_buffered_differentiableAt_x {K : ℕ}
    (eps : ℝ) (heps : 0<eps) (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal)
    (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (hZ : 0<Z) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hxw : 1+eps≤x.re+w.re)
    (hnz : ¬(((targetRow η u).excludePrimes S hS.prime).residue=1 ∧ x=1) →
      LFunction ((targetRow η u).excludePrimes S hS.prime) x≠0) :
    DifferentiableAt ℂ (fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z) x :=
  (((show Differentiable ℂ (fun x=>sourceMellinWeight W0 W1 X Y Z x w z) by
      unfold sourceMellinWeight
      fun_prop (disch := exact Or.inl (Complex.ofReal_ne_zero.mpr hZ.ne'))) x).mul_const _ |>.mul_const _).mul
    ((physicalCompensatedRow_buffered_differentiableAt_x eps heps S hS hfirst _
      _ η u x w z hx hw hz hxw hnz).const_mul _)

theorem buffered_x_rectangle {K : ℕ}
    (eps : ℝ) (heps : 0<eps) (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hfirst : FirstTail (eps/2) S) (hmax : ∀P∈S,P.IsMaximal)
    (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S) (η : Character) (u : FreeRow)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (hZ : 0<Z) (w z : ℂ) (l r T : ℝ)
    (hl : (51/100:ℝ)≤l) (hr : (51/100:ℝ)≤r) (hw : -(1/100:ℝ)≤w.re)
    (hz : (17/50:ℝ)≤z.re) (hlw : 1+eps≤l+w.re) (hrw : 1+eps≤r+w.re)
    (hnz : ∀x∈ uIcc l r ×ℂ uIcc (-T) T,
      ¬(((targetRow η u).excludePrimes S hS.prime).residue=1 ∧ x=1) →
        LFunction ((targetRow η u).excludePrimes S hS.prime) x≠0) :
    let F := fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z
    ∫t : ℝ in -T..T,F ((r:ℂ)+t*I) =
      (∫t : ℝ in -T..T,F ((l:ℂ)+t*I))+
        I*((∫v : ℝ in l..r,F ((v:ℂ)+ -T *I))- ∫v : ℝ in l..r,F ((v:ℂ)+T*I)) := by
  dsimp only
  let F := fun x=>continuedPhysicalRowKernel S hS hmax P hPS η u W0 W1 X Y Z x w z
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (l+ -T *I) (r+T*I) (by simpa using (by
        intro x hx
        have hxlo : min l r≤x.re := hx.1.1
        exact (continuedPhysicalRowKernel_buffered_differentiableAt_x eps heps S hS hfirst hmax P hPS η u
          W0 W1 X Y Z hZ x w z (show (51/100:ℝ)≤x.re by grind) hw hz (by grind) (hnz x hx)).differentiableWithinAt))
  have hd := congrArg (fun z=>-I*z) (by simpa [smul_eq_mul] using hb)
  ring_nf at hd ⊢
  simp only [I_sq] at hd
  linear_combination hd
