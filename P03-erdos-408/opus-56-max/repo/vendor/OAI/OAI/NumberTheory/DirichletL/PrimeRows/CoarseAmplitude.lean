module

public import OAI.NumberTheory.DirichletL.PrimeRows.CoarsePhysical
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedIntegral

@[expose] public noncomputable section

namespace OAI

open Set Complex

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

variable {ι : Type*} [Fintype ι]

lemma coarsePrimeCost_image {K : ℕ} (P : Fin K→PrimeIdeal) (hP : Function.Injective P) :
    coarsePrimeCost (Finset.univ.image P)=(8192:ℝ)^K*(∏i,(P i).val.absNorm:ℝ)^3 := by
  unfold coarsePrimeCost
  rw [Finset.prod_image (by intro a ha b hb hab;exact hP hab), Finset.prod_mul_distrib,←Finset.prod_pow]
  simp

lemma prime_frequency_amplitude_le_one {K : ℕ}
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (P : Fin K→PrimeIdeal)
    (hPS : ∀i,(P i).val∉S) (u : FreeRow) (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (t : ℝ) :
    ‖(∏i,(elementNorm (CompletedGauss.primaryGenerator (P i).val):ℂ)^((r:ℂ)+t*I -1))*
      frequencyWeight ((r:ℂ)+t*I) ⟨u.val,u.property.1⟩‖≤1 := by
  have hp (i : Fin K) : 1≤elementNorm (CompletedGauss.primaryGenerator (P i).val) := by
    unfold elementNorm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa only [Ideal.span_singleton_eq_bot] using
        (supported_primeGenerator_prime (P i) (outside_prime_supported S hS.bad (P i) (hPS i))).ne_zero))
  have hu : 1≤elementNorm u.val := by
    unfold elementNorm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa only [Ideal.span_singleton_eq_bot] using u.property.1))
  rw [norm_mul,norm_prod]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · apply Finset.prod_le_one₀ (fun _ _=>norm_nonneg _)
    intro i hi
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by grind)]
    simp only [sub_re,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,one_re]
    simpa using Real.rpow_le_rpow_of_exponent_le (hp i) (by linarith : r-1≤0)
  · unfold frequencyWeight
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<elementNorm u.val)]
    simpa using Real.rpow_le_rpow_of_exponent_le hu (by linarith : -r≤0)

def contourArithmeticCost {K : ℕ} (η : Character) (u : FreeRow) (P : Fin K→PrimeIdeal) : ℝ :=
  (η.modulus.absNorm:ℝ)^2*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^6*(∏i,(P i).val.absNorm:ℝ)^3

lemma contourArithmeticCost_nonneg {K : ℕ} (η : Character) (u : FreeRow) (P : Fin K→PrimeIdeal) :
    0≤contourArithmeticCost η u P := by unfold contourArithmeticCost;positivity

theorem rowAmplitudeOnLines_buffered_polynomial (K : ℕ)
    (e : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀ψ : ι→Character,∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀σ∈Icc (a+16*e) 2,∀r∈Icc (17/50:ℝ) 1,∀t : HeightSpace,|t.1.1|≤H →
      ‖rowAmplitudeOnLines S hS hmax P hPS η u σ (1-a-6*e) r t‖≤
        C*contourArithmeticCost η u P*(3+|H|)^2*(3+|t.2|)^2 := by
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (ψ : ι→Character), ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B → H≤(3*i+2:ℕ)*B → detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e → ∀x w z : ℂ,a+16*e≤x.re → x.re≤2 → |x.im|≤H → w.re=1-a-6*e → (17/50:ℝ)≤z.re → ‖star ((calibrationForSet S hmax).residueMonoid u.val)*physicalCompensatedRow S hS T hT η u x w z‖≤ C*(η.modulus.absNorm:ℝ)^2*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^6* coarsePrimeCost T*(3+|H|)^2*(3+|w.im|)^2 by
      obtain ⟨Cn,hCn,hn⟩ := calibrated_numerator_first_uniform_growth S hS hmax
      obtain ⟨Ch,hCh,hh⟩ := unselectedCorrection_first_subpower 1 (by norm_num)
      obtain ⟨Cr,hCr,hreciprocal⟩ := buffered_denominator_polynomial_growth (ι:=ι) e he he' S hS.prime
      let L : ℝ := HeckeReciprocalBound.bound 2
      have hL : 0≤L := by dsimp [L,HeckeReciprocalBound.bound];positivity
      refine ⟨L*Cr*Cn*Ch,by positivity,?_⟩
      intro η u hu T hT ψ a B H i ha ha1 hB hH hbin x w z hxl hxr hxi hw hz
      let N : ℝ := ((Ideal.span {u.val}).absNorm)
      have hwlow : -(1/100)≤w.re := by linarith
      have hn' := hn u hu w hwlow
      have hh' : ‖continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z‖≤Ch*N := by
        simpa only [Real.rpow_one] using hh _ S hS hfirst T η u x w z (by linarith) hwlow hz (by linarith)
      have hl : ‖LFunction (fixedSourcePrincipal S hS.prime) (6*z)‖≤L :=
        HeckeStripActual.LFunction_norm_le _ (by norm_num) (by simp only [Complex.mul_re];norm_num;linarith)
      have hrec := hreciprocal η u ψ a B H i ha ha1 hB hH hbin x hxl hxr hxi
      have hg : ‖∏P∈T.attach,continuedCompensatedLocal η u P.val
          (outside_prime_supported S hS.bad P.val (hT P.val P.property)) x w z
          (star (idealCoeff η P.val.val)*P.val.val.absNorm^x)
          (P.val.val.absNorm^(-w))‖≤coarsePrimeCost T := by
        rw [norm_prod]
        unfold coarsePrimeCost
        conv_rhs => rw [←Finset.prod_attach]
        apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
        intro P hP
        have hQ : (4:ℝ)≤P.val.val.absNorm := by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)
        exact (continuedCompensatedLocal_first_bound η u P.val _ hQ 2 x w z
          (by linarith) hxr hwlow hz (by grind)).trans (selectedFirstBound_polynomial (by linarith))
      rw [show star ((calibrationForSet S hmax).residueMonoid u.val)*physicalCompensatedRow S hS T hT η u x w z= LFunction (fixedSourcePrincipal S hS.prime) (6*z)* HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x * (star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS.prime u) w)* continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z* ∏P∈T.attach,continuedCompensatedLocal η u P.val (outside_prime_supported S hS.bad P.val (hT P.val P.property)) x w z (star (idealCoeff η P.val.val)*P.val.val.absNorm^x) (P.val.val.absNorm^(-w)) by
          unfold physicalCompensatedRow continuedCompensatedRow
          ring,norm_mul,norm_mul,norm_mul]
      calc
        _ ≤ L*(Cr*η.modulus.absNorm^2*N^2*(3+|H|)^2) *(Cn*N^3*(3+|w.im|)^2)*(Ch*N)*coarsePrimeCost T := by
          apply mul_le_mul _ hg (norm_nonneg _) (by positivity)
          apply mul_le_mul _ hh' (norm_nonneg _) (by positivity)
          apply mul_le_mul _ hn' (norm_nonneg _) (by positivity)
          rw [norm_mul]
          gcongr
        _ = _ := by ring
  refine ⟨C*8192^K,by positivity,?_⟩
  intro η u hu P hP hPS ψ a B H i ha haTop hB hH hbin σ hσ r hr t ht
  have hb := hbound η u hu (Finset.univ.image P) (OAI.SevenEighths.ProbeHighRowFamily.tupleOutside S P hPS) ψ a B H i ha haTop hB hH hbin
    (σ+t.1.1*I) ((1-a-6*e :ℝ)+t.2*I) (r+t.1.2*I)
    (by simpa using hσ.1) (by simpa using hσ.2) (by simpa using ht) (by simp) (by simpa using hr.1)
  simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,add_zero,zero_add] at hb
  unfold rowAmplitudeOnLines
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prime_frequency_amplitude_le_one S hS P hPS u r (by grind) hr.2 t.1.2)).trans
  apply hb.trans_eq
  rw [coarsePrimeCost_image P hP]
  unfold contourArithmeticCost
  ring
