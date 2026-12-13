module

public import OAI.NumberTheory.DirichletL.PrimeRows.CoarsePhysical
public import OAI.NumberTheory.DirichletL.PrimeRows.SliceIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open Set Complex HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
variable {ι : Type*} [Fintype ι]

section
variable {K : ℕ}

lemma coarsePrimeCost_image (P : Fin K→PrimeIdeal) (hP : Function.Injective P) :
    coarsePrimeCost (Finset.univ.image P)=(8192:ℝ)^K*(∏i,(P i).val.absNorm:ℝ)^3 := by
  unfold coarsePrimeCost
  rw [Finset.prod_image fun a ha b hb hab => hP hab, Finset.prod_mul_distrib,←Finset.prod_pow]
  simp

lemma prime_frequency_amplitude_le_one
    (S : HeckeIdeals) (hS : SourceExclusions S) (P : Fin K→PrimeIdeal)
    (hPS : ∀i,(P i).val∉S) (u : FreeRow) (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (t : ℝ) :
    ‖(∏i,(elementNorm <| CompletedGauss.primaryGenerator (P i).val:ℂ)^((r:ℂ)+t*I-1))*
      frequencyWeight ((r:ℂ)+t*I) ⟨u.val,u.property.1⟩‖≤1 := by
  have hp (i : Fin K) : 1≤elementNorm (CompletedGauss.primaryGenerator (P i).val) := by
    unfold elementNorm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| by simpa using supported_primeGenerator_prime (P i) (outside_prime_supported S hS.bad (P i) <| hPS i) |>.ne_zero
  have hu : 1≤elementNorm u.val := by
    unfold elementNorm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| by simpa using u.property.1
  rw [norm_mul,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans ?_
  · apply Finset.prod_le_one₀ fun _ _=>norm_nonneg _
    intro i hi
    rw [Complex.norm_cpow_eq_rpow_re_of_pos <| by linarith [hp i]]
    simpa using Real.rpow_le_rpow_of_exponent_le (hp i) (by linarith : r-1≤0)
  · unfold frequencyWeight
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<elementNorm u.val)]
    simpa using Real.rpow_le_rpow_of_exponent_le hu (by linarith : -r≤0)

variable (η : Character) (u : FreeRow) (P : Fin K→PrimeIdeal)

def contourArithmeticCost : ℝ :=
  (η.modulus.absNorm:ℝ)^2*𝒩 (⟮u.val⟯:HeckeIdeal)^6*(∏i,(P i).val.absNorm:ℝ)^3

lemma contourArithmeticCost_nonneg :
    0≤contourArithmeticCost η u P := by unfold contourArithmeticCost;positivity

end

section
variable (K : ℕ) (e : ℝ) (he : 0<e) (he' : e<1/1000) (S : HeckeIdeals)
  (hS : SourceExclusions S)

include he he' in
theorem rowAmplitudeOnLines_buffered_polynomial (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀ψ : ι→Character,∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀σ∈Icc (a+16*e) 2,∀r∈Icc (17/50:ℝ) 1,∀t : HeightSpace,|t.1.1|≤H →
      ‖rowAmplitudeOnLines S hS hmax P hPS η u σ (1-a-6*e) r t‖≤
        C*contourArithmeticCost η u P*(3+|H|)^2*(3+|t.2|)^2 := by
  obtain ⟨C,hC,hbound⟩ := calibrated_physicalRow_buffered_polynomial_growth (ι:=ι) e he he' S hS hfirst hmax
  refine ⟨C*(8192:ℝ)^K,by positivity,?_⟩
  intro η u hu P hP hPS ψ a B H i ha haTop hB hH hbin σ hσ r hr t ht
  have hw := prime_frequency_amplitude_le_one S hS P hPS u r (by linarith [hr.1]) hr.2 t.1.2
  have hb := hbound η u hu (Finset.univ.image P) (contourTupleOutside S P hPS) ψ a B H i ha haTop hB hH hbin
    ((σ:ℂ)+t.1.1*I) ((((1-a-6*e):ℝ):ℂ)+t.2*I) ((r:ℂ)+t.1.2*I)
    (by simpa using hσ.1) (by simpa using hσ.2) (by simpa using ht) (by simp) <| by simpa using hr.1
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
  unfold rowAmplitudeOnLines
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _) hw |>.trans
  apply hb.trans_eq
  rw [coarsePrimeCost_image P hP]
  unfold contourArithmeticCost
  ring

theorem rowAmplitudeOnLines_first_polynomial (hfirst : FirstTail (1/4) S)
    (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀υ : ℝ,-(1/100:ℝ)≤υ → ∀r∈Icc (17/50:ℝ) 1,∀t : HeightSpace,
      ‖rowAmplitudeOnLines S hS hmax P hPS η u 2 υ r t‖≤
        C*contourArithmeticCost η u P*(3+|t.2|)^2 := by
  obtain ⟨C,hC,hbound⟩ := calibrated_physicalRow_first_joint_polynomial_growth S hS hfirst hmax
  refine ⟨C*(8192:ℝ)^K,by positivity,?_⟩
  intro η u hu P hP hPS υ hυ r hr t
  have hw := prime_frequency_amplitude_le_one S hS P hPS u r (by linarith [hr.1]) hr.2 t.1.2
  have hb := hbound η u hu (Finset.univ.image P) (contourTupleOutside S P hPS)
    ((2:ℂ)+t.1.1*I) ((υ:ℂ)+t.2*I) ((r:ℂ)+t.1.2*I)
    (by simp) (by simpa using hυ) <| by simpa using hr.1
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
  have hN : (1:ℝ)≤(⟮u.val⟯:HeckeIdeal).absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| by simpa using u.property.1
  have hη := HeckeLogarithmicInput.modulus_norm_ge_one η
  have hN46 : 𝒩 (⟮u.val⟯:HeckeIdeal)^4≤𝒩 (⟮u.val⟯:HeckeIdeal)^6 :=
    pow_le_pow_right₀ hN <| by norm_num
  have hη2 : (1:ℝ)≤(η.modulus.absNorm:ℝ)^2 := by nlinarith
  have hlarge :=
    hN46.trans <| le_mul_of_one_le_left (by positivity) hη2
  unfold rowAmplitudeOnLines
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _) hw |>.trans
  apply hb.trans
  rw [coarsePrimeCost_image P hP]
  unfold contourArithmeticCost
  calc
    _ = C*(8192:ℝ)^K*𝒩 (⟮u.val⟯:HeckeIdeal)^4*(∏i,(P i).val.absNorm:ℝ)^3*(3+|t.2|)^2 := by ring
    _ ≤ C*(8192:ℝ)^K*((η.modulus.absNorm:ℝ)^2*𝒩 (⟮u.val⟯:HeckeIdeal)^6)*
        (∏i,(P i).val.absNorm:ℝ)^3*(3+|t.2|)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlarge <| mul_nonneg hC <| pow_nonneg (by norm_num) _)
        <| pow_nonneg (Finset.prod_nonneg fun i _ => Nat.cast_nonneg (P i).val.absNorm) _) <| sq_nonneg _
    _ = _ := by ring

end
open MeasureTheory

theorem uniform_buffered_x_slice_decay (K : ℕ)
    (e : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (N : ℕ)
    (r : ℝ) (hr : (17/50:ℝ)≤r) (hr1 : r≤1) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀ψ : ι→Character,∀X Y Z : ℝ,0<X → 0<Y → 0<Z → ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B →
      H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀σ∈Icc (a+16*e) 2,∀tx : ℝ,|tx|=H →
      let F := fun q : ℝ×ℝ=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)
      Integrable F (volume.prod volume) ∧
        (∫q : ℝ×ℝ,‖F q‖ ∂volume.prod volume)≤
          C*contourArithmeticCost η u P*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height H^N := by
  obtain ⟨A0,hA0,hrow0⟩ := rowAmplitudeOnLines_buffered_polynomial (ι:=ι) K e he he' S hS hfirst hmax
  obtain ⟨D,hD,hprofile⟩ := source_profile_arithmetic_slices W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (51/100) 2 r r (-(1/100)) (1/2) (by linarith) 2 <| N+2
  refine ⟨81*A0*D,by positivity,?_⟩
  intro η u hu P hP hPS ψ X Y Z hX hY hZ a B H i ha haTop hB hH hbin σ hσ tx htx
  let A := A0*contourArithmeticCost η u P
  have hA := mul_nonneg hA0 <| contourArithmeticCost_nonneg η u P
  have hrow := hrow0 η u hu P hP hPS ψ a B H i ha haTop hB hH hbin
  let G := fun q : ℝ×ℝ=>rowAmplitudeOnLines S hS hmax P hPS η u σ (1-a-6*e) r ((tx,q.1),q.2)
  have hG : Measurable G := rowAmplitudeOnLines_measurable S hS hmax P hPS η u σ (1-a-6*e) r |>.comp <| by fun_prop
  have hb (q : ℝ×ℝ) : ‖G q‖≤9*A*(3+|H|)^2*jointHeight tx q.1 q.2^2 := by
    have hh : 3+|q.2|≤3*jointHeight tx q.1 q.2 := by
      unfold jointHeight
      linarith [abs_nonneg tx,abs_nonneg q.1,abs_nonneg q.2]
    apply hrow σ hσ r ⟨hr,hr1⟩ ((tx,q.1),q.2) htx.le |>.trans
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh 2) <| by positivity) <| by ring
  have ht := hprofile σ ⟨by linarith [hσ.1],hσ.2⟩ r ⟨le_rfl,le_rfl⟩ (1-a-6*e)
    ⟨by linarith,by linarith⟩ .s tx (9*A*(3+|H|)^2) (by positivity)
    X Y Z hX hY hZ G hG.aestronglyMeasurable hb
  have ht' : Integrable (fun q : ℝ×ℝ=>continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)) (volume.prod volume) ∧
      (∫q : ℝ×ℝ,‖continuedRowOnLines S hS hmax P hPS η u W0 W1 X Y Z
        σ (1-a-6*e) r ((tx,q.1),q.2)‖ ∂volume.prod volume)≤
        9*A*(3+|H|)^2*D*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height tx^(N+2) := by
    simpa only [sliceMap,G,continuedRowOnLines_eq_amplitude] using ht
  refine ⟨ht'.1,ht'.2.trans ?_⟩
  have hheight : height tx=height H := by simp [height,htx,abs_of_nonneg <| htx ▸ abs_nonneg tx]
  have hpow : (3+|H|)^2≤9*height H^2 := by
    have hh : 3+|H|≤3*height H := by unfold height;linarith [abs_nonneg H]
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    norm_num [mul_pow] at hh'
    exact hh'
  have hden := height_pos H
  rw [hheight]
  calc
    _ ≤ 9*A*(9*height H^2)*D*(X^(1/2-r)*Z^(σ+r-1)*Y^(1-a-6*e-1))/height H^(N+2) := by
      gcongr
    _ = _ := by rw [pow_add];field_simp;ring

end OAI.SevenEighths.ProbeHighRowFamily
