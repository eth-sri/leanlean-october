module

public import OAI.NumberTheory.DirichletL.PrimeRows.TailIntegral
public import OAI.NumberTheory.DirichletL.PrimeRows.FirstTransport
public import OAI.NumberTheory.DirichletL.PrimeRows.CoarseAmplitude

public section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

theorem uniform_original_x_height_tail (K : ℕ)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (N : ℕ) (r : ℝ) (hr : (17/50:ℝ)≤r) (hr1 : r≤1) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,∀υ∈Icc (-(1/100:ℝ)) (1/2),∀X Y Z : ℝ,0<X → 0<Y → 0<Z →
      ∀H : ℝ,0≤H →
      ∫p : HeightSpace in {t : HeightSpace | |t.1.1|≤H}ᶜ,
        ‖continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 2 υ r p‖ ∂heightMeasure ≤
        C*contourArithmeticCost η u P*(X^(1/2-r)*Z^(2+r-1)*Y^(υ-1))/(1+H)^N := by
  obtain ⟨A0,hA0,hrow0⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀υ : ℝ,-(1/100:ℝ)≤υ → ∀r∈Icc (17/50:ℝ) 1,∀t : HeightSpace, ‖rowAmplitudeOnLines S hS hmax P hPS η u 2 υ r t‖≤ C*contourArithmeticCost η u P*(3+|t.2|)^2 by
      obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S),∀x w z : ℂ,x.re=2 → -(1/100:ℝ)≤w.re → (17/50:ℝ)≤z.re → ‖star ((calibrationForSet S hmax).residueMonoid u.val)* physicalCompensatedRow S hS T hT η u x w z‖≤C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^4*coarsePrimeCost T*(3+|w.im|)^2 by
          obtain ⟨Cn,hCn,hn⟩ := calibrated_numerator_first_uniform_growth S hS hmax
          obtain ⟨Ch,hCh,hh⟩ := unselectedCorrection_first_subpower 1 (by norm_num)
          let L : ℝ := HeckeReciprocalBound.bound 2
          have hL : 0≤L := by dsimp [L,HeckeReciprocalBound.bound];positivity
          refine ⟨L*L*Cn*Ch,by positivity,?_⟩
          intro η u hu T hT x w z hx hw hz
          let N : ℝ := ((Ideal.span {u.val}).absNorm)
          have hn' := hn u hu w hw
          have hl : ‖LFunction (fixedSourcePrincipal S hS.prime) (6*z)‖≤L :=
            HeckeStripActual.LFunction_norm_le _ (by norm_num) (by norm_num;linarith)
          have hrec : ‖HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x‖≤L :=
            HeckeReciprocalBound.reciprocal_norm_le _ (by norm_num) (by linarith)
          rw [show star ((calibrationForSet S hmax).residueMonoid u.val)*physicalCompensatedRow S hS T hT η u x w z= LFunction (fixedSourcePrincipal S hS.prime) (6*z)* HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x * (star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS.prime u) w)* continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z* ∏P∈T.attach,continuedCompensatedLocal η u P.val (outside_prime_supported S hS.bad P.val (hT P.val P.property)) x w z (star (idealCoeff η P.val.val)*P.val.val.absNorm^x) (P.val.val.absNorm^(-w)) by
              unfold physicalCompensatedRow continuedCompensatedRow
              ring,norm_mul,norm_mul,norm_mul]
          calc
            _ ≤ L*L *(Cn*N^3*(3+|w.im|)^2)*(Ch*N)*coarsePrimeCost T := by
              apply mul_le_mul _ (by
                  rw [norm_prod]
                  unfold coarsePrimeCost
                  conv_rhs => rw [←Finset.prod_attach]
                  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
                  intro P hP
                  apply (continuedCompensatedLocal_first_bound η u P.val _
                    (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) 2 x w z
                    (by linarith) hx.le hw hz (by linarith)).trans
                  exact selectedFirstBound_polynomial (by have hn:=hS.tail.norm_four P.val (hT P.val P.property);exact_mod_cast by omega)) (norm_nonneg _) (by positivity)
              apply mul_le_mul _ (by
                  simpa only [Real.rpow_one] using hh _ S hS hfirst T η u x w z (by linarith) hw hz
                    (by linarith)) (norm_nonneg _) (by positivity)
              apply mul_le_mul _ hn' (norm_nonneg _) (mul_nonneg hL hL)
              rw [norm_mul]
              gcongr
            _ = _ := by ring
      refine ⟨C*8192^K,by positivity,?_⟩
      intro η u hu P hP hPS υ hυ r hr t
      have hw := prime_frequency_amplitude_le_one S hS P hPS u r (by grind) hr.2 t.1.2
      have hb := hbound η u hu (Finset.univ.image P) (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS)
        (2+t.1.1*I) (υ+t.2*I) (r+t.1.2*I)
        (by simp) (by simpa using hυ) (by simpa using hr.1)
      simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
      have hη := HeckeLogarithmicInput.modulus_norm_ge_one η
      unfold rowAmplitudeOnLines
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
      apply hb.trans
      rw [coarsePrimeCost_image P hP]
      unfold contourArithmeticCost
      calc
        _ = C*(8192:ℝ)^K *((Ideal.span {u.val}).absNorm:ℝ)^4*(∏i,(P i).val.absNorm:ℝ)^3*(3+|t.2|)^2 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (show ((Ideal.span {u.val}).absNorm:ℝ)^4≤ (η.modulus.absNorm:ℝ)^2*((Ideal.span {u.val}).absNorm:ℝ)^6 from (pow_le_pow_right₀ (by
                    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
                      (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa only [Ideal.span_singleton_eq_bot] using u.property.1))) (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by nlinarith))) (mul_nonneg hC (pow_nonneg (by norm_num) _)))
            (pow_nonneg (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (P i).val.absNorm)) _)) (sq_nonneg _)
        _ = _ := by ring
  obtain ⟨D,hD,hprofile⟩ := source_profile_arithmetic_tails W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    2 2 r r (-(1/100)) (1/2) (by linarith) 2 N
  refine ⟨9*A0*D,by positivity,?_⟩
  intro η u hu P hP hPS υ hυ X Y Z hX hY hZ H hH
  let A := A0*contourArithmeticCost η u P
  have hA := mul_nonneg hA0 (contourArithmeticCost_nonneg η u P)
  have hrow := hrow0 η u hu P hP hPS
  let G := rowAmplitudeOnLines S hS hmax P hPS η u 2 υ r
  have hG : Measurable G := rowAmplitudeOnLines_measurable S hS hmax P hPS η u 2 υ r
  have hb (t : HeightSpace) : ‖G t‖≤ 9*A *jointHeight t.1.1 t.1.2 t.2^2 := by
    have hh : 3+|t.2|≤3*jointHeight t.1.1 t.1.2 t.2 := by
      unfold jointHeight
      linarith [abs_nonneg t.1.1,abs_nonneg t.1.2,abs_nonneg t.2]
    apply (hrow υ hυ.1 r ⟨hr,hr1⟩ t).trans
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh 2) hA
      _ = _ := by ring
  have ht := hprofile 2 ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ υ hυ
    _ (by positivity) X Y Z hX hY hZ G hG.aestronglyMeasurable hb
  have ht' : Integrable (continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 2 υ r) heightMeasure ∧
      ∀T : ℝ,0≤T →
      ∫p : HeightSpace in outsideBox T,‖continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 2 υ r p‖ ∂heightMeasure ≤
        9*A *D*(X^(1/2-r)*Z^(2+r-1)*Y^(υ-1))/(1+T)^N := by
    rwa [show continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z 2 υ r= fun p=>sourceMellinWeight W0 W1 X Y Z (2+p.1.1*I) (υ+p.2*I) (r+p.1.2*I)*G p by
        funext p
        exact continuedRowOnLines_eq_amplitude ..]
  apply le_trans _ ((ht'.2 H hH).trans_eq (by ring))
  apply setIntegral_mono_set ht'.1.norm.integrableOn (Filter.Eventually.of_forall (fun _=>norm_nonneg _))
  apply Filter.Eventually.of_forall
  intro p hp
  exact Or.inl (by simpa using hp)
