module

public import OAI.NumberTheory.DirichletL.Eisenstein.ArbitraryCuspPullback

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CubicEisenstein

def ramifiedTraceLambda  := 1+2*omega

lemma ramifiedEmbedding_traceLambda : eisEmbedding ramifiedTraceLambda=eisLam := by
  change eisEmbedding (1+2*omega)=1+2*EisensteinEmbedding.omega3
  rw [map_add,map_one,map_mul,map_ofNat,eisEmbedding_omega_actual]

lemma primary_add_three (a r) (ha : lambda^2∣a-1) :
    lambda^2∣a+3*r-1 := lambda_sq_dvd_three.trans (by
    convert dvd_add (three_dvd_lambda_sq.trans ha) (dvd_mul_right 3 r) using 1 ;ring)

def ninthCuspFrequency (h : Eis)  := cuspFrequency h/3

lemma cuspTransition_dilate_deriv (A v) (hA : A≠0) :
    deriv (cuspTransition A (2*A)) v=deriv (cuspTransition 1 2) (v/A)/A := by
  rw [show cuspTransition A (2*A)=fun v => cuspTransition 1 2 (v/A) by
      funext v
      unfold cuspTransition
      congr 1
      field_simp]
  simpa [Function.comp_def,id_eq,div_eq_mul_inv] using ((((cuspTransition_contDiff 1 2).differentiable (by simp) (v/A)).hasDerivAt).comp v
        ((hasDerivAt_id v).div_const A)).deriv

def cuspBaseDefectFactor (s) (x)  :=
  x ^2* deriv (deriv (cuspTransition 1 2)) x +
    (2*s-1)*(x:ℂ)* deriv (cuspTransition 1 2) x

lemma cuspSeedDefectProfile_dilate (A v) (hA : A≠0) (s) :
    cuspSeedDefectProfile A (2*A) s v=
      positiveHeightPower s v*cuspBaseDefectFactor s (v/A) := by
  rw [cuspSeedDefectProfile,cuspTransition_dilate_deriv A v hA, show deriv (deriv (cuspTransition A (2*A))) v= deriv (deriv (cuspTransition 1 2)) (v/A)/A^2 by
      rw [show deriv (cuspTransition A (2*A))= fun x => deriv (cuspTransition 1 2) (x/A)/A by
          funext x
          exact cuspTransition_dilate_deriv A x hA]
      have hd := (((((contDiff_infty_iff_deriv.mp (cuspTransition_contDiff 1 2)).2).differentiable (by simp) (v/A)).hasDerivAt).comp v
        ((hasDerivAt_id v).div_const A)).div_const A
      simp only [Function.comp_def,id_eq] at hd
      convert hd.deriv using 1
      field_simp]
  unfold cuspBaseDefectFactor
  push_cast
  field_simp

theorem cuspSeedDefectProfile_dilate_bound :
    ∃C,0≤C ∧ ∀A,1≤A → ∀v,
      ‖cuspSeedDefectProfile A (2*A) (4/3) v‖≤C*A^2 := by
  obtain ⟨B,hB⟩ := (show HasCompactSupport (cuspBaseDefectFactor (4 / 3)) by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (1:ℝ) 2))
      intro x hx
      by_contra hn
      obtain ⟨h1,h2⟩ := cuspTransition_derivatives 1 2 x (by norm_num) (by grind)
      exact hx (by simp [cuspBaseDefectFactor,h1,h2])).exists_bound_of_continuous
    (by
        have h1 := (contDiff_infty_iff_deriv.mp (cuspTransition_contDiff 1 2)).2
        have h2 := (contDiff_infty_iff_deriv.mp h1).2
        unfold cuspBaseDefectFactor
        fun_prop)
  let C := max B 0
  have hC : 0≤C := le_max_right _ _
  have hbound (x : ℝ) : ‖cuspBaseDefectFactor (4/3) x‖≤C := by grind
  refine ⟨4*C,by positivity,fun A hA v => ?_⟩
  have hApos := lt_of_lt_of_le zero_lt_one hA
  by_cases hv : v∈Set.Icc A (2*A)
  · have hvpos := hApos.trans_le hv.1
    rw [cuspSeedDefectProfile_dilate A v hApos.ne',norm_mul]
    calc
      _ ≤ _ := mul_le_mul (by
          rw [positiveHeightPower_eq_cpow _ _ hvpos,Complex.norm_cpow_eq_rpow_re_of_pos hvpos]
          norm_num
          have hh := Real.rpow_le_rpow_of_exponent_le (hA.trans hv.1) (show 4/3 ≤2 by norm_num)
          simpa using hh) (hbound (v/A)) (norm_nonneg _) (sq_nonneg v)
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_le_sq₀ hvpos.le (by positivity) |>.mpr hv.2) hC
      _ = _ := by ring
  · rw [cuspSeedDefectProfile_zero A (2*A) (4/3) v (by linarith) (by grind),norm_zero]
    positivity

theorem cubicEisensteinResidue_orthogonal_of_cusp_chart_decay
    (F) (hF : (F,(8/9:ℂ) • F)∈kernelEnergyLaplacian.graph)
    (f : KernelQuotient→ℂ) (hrep : F=ᵐ[integralQuotientVolume globalKubotaKernel] f)
    (K) (hK : 0≤K)
    (hdec : ∀M, ∀z, ∀v, ∀hv,1<v →
      ‖f (integralOrbitProjection globalKubotaKernel
        (complexMatrix M • upperPoint z v hv))‖≤K/v^3) :
    inner ℂ F cubicEisensteinResidue=0 :=
  by
      obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀A : ℝ,1≤A → ∀w : HyperbolicSpace, ‖smoothCuspSeedDefect A (2*A) (4/3) w‖≤C*A^2 by
          obtain ⟨C,hC,hbound⟩ := cuspSeedDefectProfile_dilate_bound
          exact ⟨C,hC,fun A hA w => cuspCutoffCorrection_norm_le _ _ (by positivity) (hbound A hA) w⟩
      let B : ℝ := 3/2 *(K*C)*(integralQuotientVolume globalKubotaKernel).real Set.univ
      have hb (A : ℝ) (hA : 1<A) : ‖inner ℂ F cubicEisensteinResidue‖≤B/A := by
        rw [show cubicEisensteinResidue= kernelEisensteinResidueVector A (2*A) (by linarith) (by linarith) from (by
            apply kernelL2_eq_of_compact_restrictions
            intro S hS
            exact kernelEisensteinResidueVector_restrict_cutoff_eq S hS 2 3 A (2*A) (by norm_num) (by norm_num) hA (by linarith)),kernelEisensteinResidueVector_pairing,norm_mul]
        norm_num
        calc
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show ‖inner ℂ F (kernelL2Defect A (2*A) (by linarith) (by linarith) (4/3))‖≤ K*C/A *(integralQuotientVolume globalKubotaKernel).real Set.univ by
                rw [L2.inner_def]
                apply norm_integral_le_of_norm_le_const
                filter_upwards [hrep,kernelL2Defect_ae_eq A (2*A) (by linarith) (by linarith) (4/3)] with q hf hd
                rw [hf,hd,RCLike.inner_apply,norm_mul]
                simpa only [starRingEnd_apply,norm_star,mul_comm] using
                  show ‖f q‖*‖kernelQuotientDefect A (2*A) (4/3) q‖≤K*C/A by
                      induction q using Quotient.inductionOn with
                      | _ w =>
                        change ‖f _‖*
                          ‖smoothCuspSeedDefect A (2*A) (4/3) w‖≤_
                        by_cases hz : smoothCuspSeedDefect A (2*A) (4/3) w=0
                        · rw [hz,norm_zero,mul_zero]
                          positivity
                        obtain ⟨r,hr,hr'⟩ := show ∃r : CuspCosets, A≤cosetHeight r w ∧ cosetHeight r w≤ 2*A by
                            by_contra hn
                            apply hz
                            unfold smoothCuspSeedDefect cuspCutoffCorrection
                            calc
                              _ = ∑'r : CuspCosets, (0:ℂ) := by
                                apply tsum_congr
                                intro r
                                have hout : cosetHeight r w<A ∨ 2*A <cosetHeight r w := by
                                  grind
                                simp [cuspCutoffTerm,cuspSeedDefectProfile_zero A (2*A) (4/3) _ (by linarith) hout]
                              _ = 0 := tsum_zero
                        calc
                          _ ≤ _ := mul_le_mul (show ‖f (integralOrbitProjection globalKubotaKernel w)‖≤K/A^3 by
                              apply ((show ∀w : HyperbolicSpace, ∀r : CuspCosets,1<cosetHeight r w → ‖f (integralOrbitProjection globalKubotaKernel w)‖≤K/ cosetHeight r w ^3 by
                                  intro w r
                                  induction r using Quotient.inductionOn with
                                  | _ M =>
                                    intro hr
                                    change 1<cosetHeight (cosetOf M) w at hr
                                    change _≤K/ cosetHeight (cosetOf M) w ^3
                                    rw [cosetHeight_cosetOf] at hr ⊢
                                    obtain ⟨z,v,hv,hpt⟩ := upperPoint_surjective (complexMatrix M • w)
                                    rw [show hyperbolicHeight (complexMatrix M • w)=v by rw [←hpt,hyperbolicHeight_upperPoint]] at hr ⊢
                                    have he : complexMatrix M⁻¹ • upperPoint z v hv=w := by
                                      rw [hpt,map_inv,inv_smul_smul]
                                    grind) w r (hA.trans_le hr)).trans
                              gcongr) (hbound A hA.le w) (norm_nonneg _) (by positivity)
                          _ = K*C/A := by field_simp) (by norm_num)
          _ = _ := by ring
        exact hF
      apply norm_eq_zero.mp
      by_contra hn
      have hnpos : 0<‖inner ℂ F cubicEisensteinResidue‖ := by positivity
      let A := B/‖inner ℂ F cubicEisensteinResidue‖+2
      have hA : 1<A := by
        linarith [div_nonneg (show 0≤B by positivity) hnpos.le]
      have hh := (le_div_iff₀ (zero_lt_one.trans hA)).mp (hb A hA)
      have he : ‖inner ℂ F cubicEisensteinResidue‖*A=B+2*‖inner ℂ F cubicEisensteinResidue‖ := by
        dsimp [A]
        field_simp
      rw [he] at hh
      linarith

end CubicEisenstein

open scoped MatrixGroups

namespace CubicKubota

lemma exists_congruent_cusp_completion (A : SL(2,Eis)) (x y : Eis)
    (hxy : IsCoprime x y) (hx : (3:Eis)∣x-A 0 0) (hy : (3:Eis)∣y-A 1 0) :
    ∃ N : SL(2,Eis), N 0 0=x ∧ N 1 0=y ∧ N*A⁻¹∈levelThree := by
  obtain ⟨u,v,huv⟩ := hxy
  let t := u*A 0 1+v*A 1 1
  let N : SL(2,Eis) := ⟨!![x,-v+x*t;y,u+y*t],by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  have hd : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
    simpa only [Matrix.det_fin_two] using A.property
  have hr : 3∣1+y*A 0 1-x*A 1 1 := by
    convert dvd_sub (dvd_mul_of_dvd_left hy (A 0 1))
      (dvd_mul_of_dvd_left hx (A 1 1)) using 1 ; linear_combination -hd
  refine ⟨N,rfl,rfl,?_⟩
  change Matrix.SpecialLinearGroup.map (n:=Fin 2)
    (Ideal.Quotient.mk (Ideal.span {3})) (N*A⁻¹)=1
  rw [map_mul,map_inv,show Matrix.SpecialLinearGroup.map (n:=Fin 2) (Ideal.Quotient.mk (Ideal.span {3})) N = Matrix.SpecialLinearGroup.map (n:=Fin 2) (Ideal.Quotient.mk (Ideal.span {3})) A by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
        (Ideal.mem_span_singleton.mpr ((show ∀i j,3∣N i j-A i j by
            intro i j
            fin_cases i <;> fin_cases j
            · exact hx
            · convert dvd_mul_of_dvd_left hr (-v) using 1 ; dsimp [N,t] ; grind
            · exact hy
            · convert dvd_mul_of_dvd_left hr u using 1 ; dsimp [N,t] ; grind) i j)),mul_inv_cancel]

private lemma bounded_power_factor (p a : Eis) (n) :
    ∃ j≤n,∃b,a=p^j*b ∧ (j=n ∨ ¬p∣b) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    by_cases h:p∣a
    · obtain ⟨a',rfl⟩:=h
      obtain ⟨j,hj,b,hab,hb⟩:=ih a'
      refine ⟨j+1,Nat.succ_le_succ hj,b,?_,?_⟩
      · grind
      grind
    · exact ⟨0,Nat.zero_le _,a,by simp,Or.inr h⟩

lemma cube_average_cusp_reduction (A) (p q)
    (hp : Prime p) (hprimary : lambda^2∣p-1) :
    ∃ j≤3,∃N : SL(2,Eis),
      A 0 0+3*q*A 1 0=p^j*N 0 0 ∧
      p^3*A 1 0=p^j*N 1 0 ∧ N*A⁻¹∈levelThree ∧
      (j=3 ∨ ¬p∣N 0 0) ∧
      N.val⁻¹*(!![1,3*q;0,p^3]*A.val)=
        !![p^j,(N.val⁻¹*(!![1,3*q;0,p^3]*A.val)) 0 1;0,p^(3-j)] := by
  let a:=A 0 0+3*q*A 1 0
  have haC:IsCoprime a (A 1 0) := by
    have hd : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
      simpa only [Matrix.det_fin_two] using A.property
    refine ⟨A 1 1,-(A 0 1+3*q*A 1 1),?_⟩
    grind
  obtain ⟨j,hj,b,hab,hb⟩:=bounded_power_factor p a 3
  have hbC:IsCoprime b (A 1 0) := by
    rw [hab] at haC
    exact haC.of_mul_left_right
  have hpow (k:ℕ):3∣p^k-1 := by
    simpa using (CubicJacobiGlobal.three_dvd_primary_sub_one p hprimary).trans (sub_dvd_pow_sub_pow p 1 k)
  obtain ⟨N,hN0,hN1,hNA⟩:=exists_congruent_cusp_completion A b _ (show IsCoprime b (p^(3-j)*A 1 0) by
      rcases hb with h | h
      · simpa [h] using hbC
      · exact ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right).mul_right hbC) (by
      convert dvd_sub (show (3:Eis)∣a-A 0 0 by
          refine ⟨q*A 1 0,?_⟩
          ring) (show (3:Eis)∣a-b by
          rw [hab]
          convert dvd_mul_of_dvd_left (hpow j) b using 1
          ring) using 1
      ring) (show (3:Eis)∣p^(3-j)*A 1 0-A 1 0 by
      convert dvd_mul_of_dvd_left (hpow (3-j)) (A 1 0) using 1
      ring)
  have hA:a=p^j*N 0 0:=by grind
  have hC:p^3*A 1 0=p^j*N 1 0:=by
    rw [hN1,←mul_assoc,←pow_add,Nat.add_sub_of_le hj]
  refine ⟨j,hj,N,hA,hC,hNA,?_,?_⟩
  · grind
  · exact show N.val⁻¹ * (!![1,3*q;0, p ^ 3] * A.val) = !![p ^ j,(N.val⁻¹ * (!![1,3*q;0, p ^ 3] * A.val)) 0 1;0, p ^ (3 - j)] by
      have hg := (pow_ne_zero j hp.ne_zero)
      have hdet : p ^ 3 = p ^ j * p ^ (3 - j) := (by rw [←pow_add,Nat.add_sub_of_le hj])
      have hNdet : N 0 0*N 1 1-N 0 1*N 1 0=1 := by
        simpa only [Matrix.det_fin_two] using N.property
      have hAdet : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
        simpa only [Matrix.det_fin_two] using A.property
      have hinv : N.val⁻¹ = !![N 1 1,-N 0 1;-N 1 0,N 0 0] := by
        rw [Matrix.inv_def,Matrix.SpecialLinearGroup.det_coe,Ring.inverse_one,one_smul,Matrix.adjugate_fin_two]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · norm_num [hinv,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
        grind
      · rfl
      · norm_num [hinv,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
        grind
      · norm_num [hinv,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
        apply mul_left_cancel₀ hg
        grind
