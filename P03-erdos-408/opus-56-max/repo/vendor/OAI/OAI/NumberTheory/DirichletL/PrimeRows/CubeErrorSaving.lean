module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralErrorSaving
public import OAI.NumberTheory.DirichletL.PrimeRows.CentralCube

public section

namespace OAI

open Set

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

variable {ι : Type*} [Fintype ι]

theorem original_row_cube_arbitrary_saving (K : ℕ) (τ saving b ζ : ℝ)
    (hτ : 0<τ) (hb : 0<b) (hζ : ζ≤1/48)
    (e : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀ψ : ι→Character,∀Z : ℝ,1≤Z →
      ((Ideal.span {u.val}:Ideal O).absNorm:ℝ)≤Z^((13/16:ℝ)+ζ) →
      ∀length : Fin K→ℝ, ∑j,length j =(1/6:ℝ) →
      (∀j,((P j).val.absNorm:ℝ)≤b*Z^ length j) →
      ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B → Z^τ≤H → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ‖rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val)
          W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z u-
        centralCubeIntegral S hS hmax P hPS η u W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z a e H‖≤
        C*(η.modulus.absNorm:ℝ)^2*Z^(-saving) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((17/2:ℝ)+saving)/τ)
  have hN' : (17/2:ℝ)+saving<τ*N := (div_lt_iff₀ hτ).mp hN |>.trans_eq (mul_comm _ _)
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 1≤Z → ∀a B H : ℝ,∀i : ℕ, (51/100:ℝ)≤a → a≤1 → 2<B → 0≤H → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ‖rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val) W0 W1 X Y Z u- centralCubeIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
      obtain ⟨C0,hC0,h0⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 1≤Z → ∀a B H : ℝ,∀i : ℕ, (51/100:ℝ)≤a → a≤1 → 2<B → 0≤H → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ‖rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val) W0 W1 X Y Z u- centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
          obtain ⟨C0,hC0,h0⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 1≤Z → ∀a B H : ℝ,∀i : ℕ, (51/100:ℝ)≤a → a≤1 → 2<B → 0≤H → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ‖rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val) W0 W1 X Y Z u- centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
              obtain ⟨Cj,hCj,hjoin0⟩ := uniform_buffered_horizontal_join_decay (ι:=ι) K e he he' S hS hmax hfirst
                W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N (17/50) le_rfl (by norm_num)
              obtain ⟨Ct,hCt,htail0⟩ := uniform_original_x_height_tail K S hS hmax (hfirst.mono_parameter (by linarith))
                W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N (17/50) le_rfl (by norm_num)
              let n : ℂ := (1/(2*Real.pi):ℝ)^3
              refine ⟨‖n‖*(2*Cj+Ct),by positivity,?_⟩
              intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
              have htail := htail0 η u hu P hP hPS
              have hcost := contourArithmeticCost_nonneg η u P
              have hZ0 : 0<Z := by linarith
              let k := fun σ p=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z σ (1-a-6*e) (17/50) p
              let E : Set HeightSpace := {t | |t.1.1|≤H}
              let J := fun tx=>∫q : ℝ×ℝ,(∫v : ℝ in (a+16*e)..2,k v ((tx,q.1),q.2)) ∂MeasureTheory.MeasureSpace.volume.prod MeasureTheory.MeasureSpace.volume
              let tail := ∫p : HeightSpace in Eᶜ,k 2 p ∂heightMeasure
              let A : ℝ := contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N
              have hj (tx : ℝ) (htx : |tx|=H) : ‖J tx‖≤Cj*A := by
                apply (MeasureTheory.norm_integral_le_integral_norm _).trans
                have hb := ((hjoin0 η u hu P hP hPS ψ) X Y Z hX hY hZ0 a B H i ha haTop hB hH hbin tx htx).2
                rw [scaleBound_eq_rpow_of_one_le hZ (by norm_num)] at hb
                convert hb using 1 ; ring
              have ht : ‖tail‖≤Ct*A := by
                apply (MeasureTheory.norm_integral_le_integral_norm _).trans
                convert htail (1-a-6*e) ⟨by linarith,by linarith⟩ X Y Z hX hY hZ0 H hH0 using 1 ; dsimp [tail,k,E,A,height] ; rw [abs_of_nonneg hH0] ; ring
              rw [show rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val) W0 W1 X Y Z u- centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H=n*(Complex.I*(J (-H)-J H)+tail) by
                  rw [(rowIntegral_central_decomposition e a B H i he he' ha haTop hB hH0 hH S hS hmax hfirst
                        P hP hPS η u hu ψ hbin W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ0).2]
                  dsimp [centralRowIntegral,n,J,tail,k,E]
                  ring,norm_mul]
              calc
                _ ≤ ‖n‖*(‖J (-H)‖+‖J H‖+‖tail‖) := by
                  apply mul_le_mul_of_nonneg_left _ (norm_nonneg n)
                  apply (norm_add_le (Complex.I*(J (-H)-J H)) tail).trans
                  rw [norm_mul,Complex.norm_I,one_mul]
                  exact add_le_add (norm_sub_le (J (-H)) (J H)) (le_refl ‖tail‖)
                _ ≤ ‖n‖*(Cj*A+Cj*A+Ct*A) := by
                  gcongr
                  · exact hj _ (by rw [abs_neg,abs_of_nonneg hH0])
                  · exact hj H (abs_of_nonneg hH0)
                _ = _ := by ring
          obtain ⟨C1,hC1,h1⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀a B H : ℝ,∀i : ℕ, (51/100:ℝ)≤a → a≤1 → 2<B → 0≤H → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ‖centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(a+16*e+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
              obtain ⟨C,hC,hbound⟩ := uniform_central_w_height_tail (ι:=ι) K e he he' S hS hmax hfirst
                W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N (17/50) le_rfl (by norm_num)
              let n : ℂ := (1/(2*Real.pi):ℝ)^3
              refine ⟨‖n‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
              intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
              let E : Set HeightSpace := {t | |t.1.1|≤H}
              let T : Set HeightSpace := {t | |t.1.1|≤H ∧ |t.2|≤H}
              let R : Set HeightSpace := {t | |t.1.1|≤H ∧ H < |t.2|}
              let f := continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z (a+16*e) (1-a-6*e) (17/50)
              have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
              have hi : MeasureTheory.IntegrableOn f E heightMeasure := continuedPhysicalRowKernel_buffered_integrable e a B H i he he' ha haTop hB hH
                S hS hmax hfirst P hPS η u hu ψ hbin W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
                (a+16*e) (17/50) le_rfl (by linarith) le_rfl
              have hdiff : E\T=R := by
                ext t
                change |t.1.1|≤H ∧ ¬(|t.1.1|≤H ∧ |t.2|≤H) ↔ |t.1.1|≤H ∧ H < |t.2|
                constructor
                · grind
                grind
              rw [show centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H= n* ∫t in R,f t ∂heightMeasure by
                  rw [← hdiff,MeasureTheory.setIntegral_sdiff (show MeasurableSet T from hE.inter (measurableSet_le (show Measurable (fun t : HeightSpace => |t.2|) by fun_prop) measurable_const)) hi (fun t ht=>ht.1)]
                  dsimp [centralRowIntegral,centralRectangleIntegral,n,E,T,f]
                  ring,norm_mul]
              calc
                _ ≤ _ := mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (norm_nonneg _)
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (hbound η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
                    _ ⟨le_rfl,by linarith⟩) (norm_nonneg _)
                _ = _ := by ring
          refine ⟨C0+C1,add_nonneg hC0 hC1,?_⟩
          intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
          have hcost := contourArithmeticCost_nonneg η u P
          have hz : Z^(a+16*e+ 17/50 -1)≤Z^(2+(17/50:ℝ)-1) :=
            Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
          apply (norm_sub_le_norm_sub_add_norm_sub _ (centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H) _).trans
          exact (add_le_add (h0 η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin) (show ‖centralRowIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C1*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
              apply (h1 η u hu P hP hPS ψ X Y Z hX hY (by linarith) a B H i ha haTop hB hH0 hH hbin).trans
              gcongr
              exact pow_nonneg (height_pos _).le _)).trans_eq (by ring)
      obtain ⟨C1,hC1,h1⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S, ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀a B H : ℝ,∀i : ℕ, (51/100:ℝ)≤a → a≤1 → 2<B → 0≤H → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ‖centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralCubeIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(a+16*e+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
          obtain ⟨C,hC,hbound⟩ := uniform_central_z_height_tail (ι:=ι) K e he he' S hS hmax hfirst
            W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N (17/50) le_rfl (by norm_num)
          let n : ℂ := ((1/(2*Real.pi):ℝ):ℂ)^3
          refine ⟨‖n‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
          intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
          let E : Set HeightSpace := {t | |t.1.1|≤H ∧ |t.2|≤H}
          let T : Set HeightSpace := {t | (|t.1.1|≤H ∧ |t.2|≤H) ∧ |t.1.2|≤H}
          let R : Set HeightSpace := {t | (|t.1.1|≤H ∧ |t.2|≤H) ∧ H < |t.1.2|}
          let f := continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z (a+16*e) (1-a-6*e) (17/50)
          have hi0 := continuedPhysicalRowKernel_buffered_integrable e a B H i he he' ha haTop hB hH
            S hS hmax hfirst P hPS η u hu ψ hbin W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
            (a+16*e) (17/50) le_rfl (by linarith) le_rfl
          have hi : MeasureTheory.IntegrableOn f E heightMeasure := hi0.mono_set (fun t ht=>ht.1)
          have hdiff : E\T=R := by
            ext t
            change (|t.1.1|≤H ∧ |t.2|≤H) ∧ ¬((|t.1.1|≤H ∧ |t.2|≤H) ∧ |t.1.2|≤H) ↔ (|t.1.1|≤H ∧ |t.2|≤H) ∧ H < |t.1.2|
            constructor
            · grind
            grind
          rw [show centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralCubeIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H= n* ∫t in R,f t ∂heightMeasure by
              rw [← hdiff,MeasureTheory.setIntegral_sdiff (show MeasurableSet T from ((measurableSet_le (show Measurable (fun t : HeightSpace=>|t.1.1|) by fun_prop) measurable_const).inter
                    (measurableSet_le (show Measurable (fun t : HeightSpace=>|t.2|) by fun_prop) measurable_const)).inter (measurableSet_le (show Measurable (fun t : HeightSpace => |t.1.2|) by fun_prop) measurable_const)) hi (fun t ht=>ht.1)]
              dsimp [centralRectangleIntegral,centralCubeIntegral,n,E,T,f]
              ring,norm_mul]
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (norm_nonneg _)
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (by
                  apply le_trans _ (hbound η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
                    _ ⟨le_rfl,by linarith⟩)
                  apply MeasureTheory.setIntegral_mono_set ((show MeasureTheory.IntegrableOn (fun t=>‖f t‖) {t : HeightSpace | |t.1.1|≤H} heightMeasure from hi0.norm).mono_set (fun t ht=>ht.1)) (Filter.Eventually.of_forall (fun _=>norm_nonneg _))
                  exact Filter.Eventually.of_forall (fun t ht=>⟨ht.1.1,ht.2⟩)) (norm_nonneg _)
            _ = _ := by ring
      refine ⟨C0+C1,add_nonneg hC0 hC1,?_⟩
      intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin
      have hcost := contourArithmeticCost_nonneg η u P
      have hz : Z^(a+16*e+ 17/50 -1)≤Z^(2+(17/50:ℝ)-1) :=
        Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H) _).trans
      exact (add_le_add (h0 η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH0 hH hbin) (show ‖centralRectangleIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H- centralCubeIntegral S hS hmax P hPS η u W0 W1 X Y Z a e H‖≤ C1*contourArithmeticCost η u P*(X^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*Y^(1-a-6*e -1))/height H^N by
          apply (h1 η u hu P hP hPS ψ X Y Z hX hY (by linarith) a B H i ha haTop hB hH0 hH hbin).trans
          gcongr
          exact pow_nonneg (height_pos _).le _)).trans_eq (by ring)
  refine ⟨C*(b^K)^3,mul_nonneg hC (pow_nonneg (pow_nonneg hb.le _) _),?_⟩
  intro η u hu P hP hPS ψ Z hZ huZ length hl hp a B H i ha haTop hB hHlo hH hbin
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  have hH0 := (Real.rpow_nonneg hZ0.le τ).trans hHlo
  have hden : Z^(τ*N)≤height H^N := by
    rw [Real.rpow_mul_natCast hZ0.le]
    apply pow_le_pow_left₀ (Real.rpow_nonneg hZ0.le _) (hHlo.trans _) N
    simp only [height,abs_of_nonneg hH0]
    linarith
  apply (hbound η u hu P hP hPS ψ (Z^(17/48)) (Z^(23/48)) Z
        (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ a B H i ha haTop hB hH0 hH hbin).trans
  calc
    _ ≤ C*(η.modulus.absNorm^2*(b^K)^3*Z^(13/2:ℝ))*Z^(2:ℝ)/height H^N := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (height_pos _).le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by
          have hZ0 : 0<Z := lt_of_lt_of_le zero_lt_one hZ
          have hp := by
              calc
                _ ≤ _ := Finset.prod_le_prod₀ (fun j _=>Nat.cast_nonneg _) (fun j _=>hp j)
                _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_sum_of_pos hZ0,hl]
          have hp0 : 0≤∏j,((P j).val.absNorm:ℝ) := by positivity
          unfold contourArithmeticCost
          calc
            _ ≤ _ := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (huZ.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hZ (show 13/16 +ζ≤1 by linarith))) 6) (sq_nonneg _))
                (pow_le_pow_left₀ hp0 hp 3) (pow_nonneg hp0 3) (mul_nonneg (sq_nonneg _) (pow_nonneg hZ0.le 6))
            _ = _ := by
              rw [mul_pow,←Real.rpow_mul_natCast hZ0.le,←Real.rpow_natCast Z 6]
              have heq : Z^(6:ℝ)*Z^((1/6:ℝ)*(3:ℕ))=Z^(13/2:ℝ) := by rw [←Real.rpow_add hZ0];norm_num
              grind) hC) (by
          have hZ0 := lt_of_lt_of_le zero_lt_one hZ
          simp_rw [←Real.rpow_mul hZ0.le]
          rw [←Real.rpow_add hZ0,←Real.rpow_add hZ0]
          exact Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith)) (by positivity) (by positivity)
    _ = C*(b^K)^3*η.modulus.absNorm^2 *(Z^(17/2:ℝ)/height H^N) := by
      have hh : Z^(13/2:ℝ)*Z^(2:ℝ)=Z^(17/2:ℝ) := by rw [←Real.rpow_add hZ0];norm_num
      rw [←hh]
      ring
    _ ≤ C*(b^K)^3*η.modulus.absNorm^2 *(Z^(17/2:ℝ)/Z^(τ*N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [←Real.rpow_sub hZ0]
        exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
