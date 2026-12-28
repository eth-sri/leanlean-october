module

public import OAI.NumberTheory.DirichletL.PrimeRows.DyadBound
public import OAI.NumberTheory.DirichletL.PrimeRows.Measurable
public import OAI.NumberTheory.DirichletL.PrimeRows.ProfileIntegral

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

def physicalDyadNorm {K : ℕ} (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (η : Character) (R : Finset FreeRow)
    (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S)
    (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ) (x w z : ℂ) : ℝ :=
  ∑u∈R,∑P: ∀i,T i,‖frequencyWeight z ⟨u.val,u.property.1⟩*
    calibratedTupleValue S hS hmax η u (fun i=>(P i).val)
      (fun i=>hT i (P i).val (P i).property) W Y x w z‖

lemma physicalDyadNorm_nonneg {K : ℕ} (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (η : Character) (R : Finset FreeRow)
    (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S)
    (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ) (x w z : ℂ) :
    0≤physicalDyadNorm S hS hmax η R T hT W Y x w z := Finset.sum_nonneg fun u hu=>Finset.sum_nonneg fun P hP=>norm_nonneg _

theorem calibrated_physical_dyad_integral (K : ℕ) (e δ a b r B σ υ : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1)
    (ha : 0<a) (hb : 0<b) (hr : (17/50:ℝ)≤r) (hB : 0≤B)
    (hσ : (7/8:ℝ)≤σ) (hσβ : HeckeZeroSupremum.beta+8*e≤σ) (hυ : (1/2:ℝ)≤υ)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U → ∀R : Finset FreeRow,
      (∀u∈R,u.val≠1 ∧ U≤((Ideal.span {u.val}:Ideal O).absNorm:ℝ) ∧
        ((Ideal.span {u.val}:Ideal O).absNorm:ℝ)≤2*U) →
      ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) →
      ∀(Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ),
      (∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      ∀X Y0 Z : ℝ,0<X → 0<Y0 → 0<Z →
      Integrable (fun p : HeightSpace=>‖sourceMellinWeight W0 W1 X Y0 Z
        ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖*
          physicalDyadNorm S hS hmax η R T hT W Y
            ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)) heightMeasure ∧
      ∫p : HeightSpace,‖sourceMellinWeight W0 W1 X Y0 Z
        ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)‖*
          physicalDyadNorm S hS hmax η R T hT W Y
            ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I) ∂heightMeasure
      ≤C*(η.modulus.absNorm:ℝ)^δ*U^(8/5+δ-r)*(∏i, Y i ^r)*
        (X^(1/2-r)*Z^(σ+r-1)*Y0^(υ-1)) := by
  obtain ⟨C,hC,hD⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U → ∀R : Finset FreeRow, (∀u∈R,u.val≠1 ∧ U≤((Ideal.span {u.val}:Ideal O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal O).absNorm:ℝ)≤2*U) → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀(Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ), (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) → ∀(x w z : ℂ),(7/8:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re → (1/2:ℝ)≤w.re → z.re=r → ∑u∈R,∑P: ∀i,T i,‖frequencyWeight z ⟨u.val,u.property.1⟩* calibratedTupleValue S hS hmax η u (fun i=>(P i).val) (fun i=>hT i (P i).val (P i).property) W Y x w z‖ ≤ C*(η.modulus.absNorm:ℝ)^δ*U^(8/5+δ-r)* (∏i, Y i ^r)*(3+|x.im|)^2*(3+|w.im|)^2 by
      obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀(Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ), (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) → ∀(x w z : ℂ),(7/8:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re → (1/2:ℝ)≤w.re → z.re=r → ∑P: ∀i,T i,‖calibratedTupleValue S hS hmax η u (fun i=>(P i).val) (fun i=>hT i (P i).val (P i).property) W Y x w z‖ ≤ C*(η.modulus.absNorm:ℝ)^δ*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(3/5+δ)* (∏i, Y i ^r)*(3+|x.im|)^2*(3+|w.im|)^2 by
          obtain ⟨CL,hCL,hL⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(x w z : ℂ), HeckeZeroSupremum.beta+8*e≤x.re → (1/2:ℝ)≤w.re → (17/50:ℝ)≤z.re → ‖star ((calibrationForSet S hmax).residueMonoid u.val)* (LFunction (fixedSourcePrincipal S hS.prime) (6*z)* HeckeOrigin.continued (rowCharacter S hS.prime u) w* HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x)‖≤ C*(η.modulus.absNorm:ℝ)^(δ/2)*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(3/5+ δ/2)* (3+|x.im|)^2*(3+|w.im|)^2 by
              obtain ⟨Cn,hCn,hn⟩ := calibrated_numerator_positive_growth (1/2) (δ/2 /2) (by norm_num) (by linarith) S hS hmax
              obtain ⟨Cr,hCr,hr⟩ := targetRow_reciprocal_growth e (δ/2 /2) he he' (by linarith) (by linarith) S hS.prime
              let B : ℝ := HeckeReciprocalBound.bound 2
              have hB : 0≤B := tsum_nonneg (fun _=>norm_nonneg _)
              refine ⟨(1+B)*Cn*Cr,by positivity,?_⟩
              intro η u hu x w z hx hw hz
              let N : ℝ := ((Ideal.span {u.val}).absNorm:ℝ)
              have hN : 0<N := by
                dsimp [N]
                exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                  (Ideal.span_singleton_eq_bot.not.mpr u.property.1))
              have hn' := hn u hu w hw
              have hr' := hr η u x hx
              have hz' : ‖LFunction (fixedSourcePrincipal S hS.prime) (6*z)‖≤1+B := by
                apply (HeckeStripActual.LFunction_norm_le _ (by norm_num : (1:ℝ)<2) (s:=6*z) ?_).trans
                · grind
                · norm_num [Complex.mul_re];linarith
              have hη : (η.modulus.absNorm:ℝ)^(δ/2 /2)≤η.modulus.absNorm^(δ/2) :=
                Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one η) (by linarith)
              rw [show star ((calibrationForSet S hmax).residueMonoid u.val)* (LFunction (fixedSourcePrincipal S hS.prime) (6*z)* HeckeOrigin.continued (rowCharacter S hS.prime u) w* HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x)= LFunction (fixedSourcePrincipal S hS.prime) (6*z)* (star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS.prime u) w)* HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x by ring,norm_mul,norm_mul]
              calc
                _ ≤ (1+B)*(Cn*N^(3/5+ δ/2 /2)*(3+|w.im|)^2)*
                    (Cr*(η.modulus.absNorm:ℝ)^(δ/2 /2)*N^(δ/2 /2)*(3+|x.im|)^2) := by
                  apply mul_le_mul _ hr' (norm_nonneg _) (by positivity)
                  gcongr
                _ ≤ (1+B)*(Cn*N^(3/5+ δ/2 /2)*(3+|w.im|)^2)*
                    (Cr*(η.modulus.absNorm:ℝ)^(δ/2)*N^(δ/2 /2)*(3+|x.im|)^2) := by gcongr
                _ = (1+B)*Cn*Cr *(η.modulus.absNorm:ℝ)^(δ/2)*N^(3/5+ δ/2)*(3+|x.im|)^2*(3+|w.im|)^2 := by
                  have hp : N^(3/5+ δ/2 /2)*N^(δ/2 /2)=N^(3/5+ δ/2) := by
                    rw [←Real.rpow_add hN]
                    congr 1
                    ring
                  grind
          obtain ⟨CG,hCG,hG⟩ := show ∃C : ℝ,0<C ∧ ∀(eps : ℝ) (S : Finset (Ideal O)) (hS : SourceExclusions S) (_hfirst : FirstTail eps S) (η : Character) (u : FreeRow) (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→OAI.CanonicalQuadraticSieve.Supported P.val ∧ (4:ℝ)≤P.val.absNorm) (Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ), (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) → ∀(x w z : ℂ),(7/8:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r → 1+eps≤x.re+w.re → ∑P : ∀i,T i,‖continuedCorrection (markExclusions S (Finset.univ.image (fun i=>(P i).val))) (markedSourceExclusions S hS (Finset.univ.image (fun i=>(P i).val))) η u x w z* ∏i,W i (((P i).val.val.absNorm:ℝ)/Y i)*((P i).val.val.absNorm:ℂ)^(z-1)* continuedCompensatedLocal η u (P i).val (hT i (P i).val (P i).property).1 x w z (star (idealCoeff η (P i).val.val)*((P i).val.val.absNorm:ℂ)^x) (((P i).val.val.absNorm:ℂ)^(-w))‖ ≤C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(δ/2)*∏i, Y i ^r by
              obtain ⟨C₁,hC₁,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→OAI.CanonicalQuadraticSieve.Supported P.val ∧ (4:ℝ)≤P.val.absNorm) (Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ), (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) → ∀(x w z : ℂ),(7/8:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r → ∑P : ∀i, T i,‖∏i, W i (((P i).val.val.absNorm:ℝ)/Y i)*((P i).val.val.absNorm:ℂ)^(z-1)* continuedCompensatedLocal η u (P i).val (hT i (P i).val (P i).property).1 x w z (star (idealCoeff η (P i).val.val)*((P i).val.val.absNorm:ℂ)^x) (((P i).val.val.absNorm:ℂ)^(-w))‖ ≤C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(δ/2 /2)*∏i, Y i ^r by
                  let d : ℝ := δ/2 /2 /(K+1)
                  obtain ⟨C,hC,hmain⟩ := continued_selected_slot_bound d a b r B (by positivity) ha hb hr hB
                  refine ⟨C^K,pow_pos hC K,?_⟩
                  intro η u T hT Y hY W hWS hWB x w z hx hw hz
                  let N : ℝ := ((Ideal.span {u.val}).absNorm)
                  have hN : 1≤N := by
                    dsimp [N]
                    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
                      (Ideal.span_singleton_eq_bot.not.mpr u.property.1))
                  have hdK : d*K≤ δ/2 /2 := by
                    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
                    nlinarith
                  let F : ∀i:Fin K,T i→ℂ := fun i P=>
                    W i (P.val.val.absNorm/Y i)*P.val.val.absNorm^(z-1)*
                      continuedCompensatedLocal η u P.val (hT i P.val P.property).1 x w z
                        (star (idealCoeff η P.val.val)*P.val.val.absNorm^x) (P.val.val.absNorm^(-w))
                  simp_rw [norm_prod]
                  rw [←Fintype.prod_sum (fun i P=>‖F i P‖)]
                  calc
                    _ ≤ ∏i:Fin K, C*N^d* Y i ^r := by
                      apply Finset.prod_le_prod₀
                      · intro i _; positivity
                      · intro i _; exact hmain η u (T i) (hT i) (Y i) (hY i) (W i) (hWS i) (hWB i) x w z hx hw hz
                    _ = C^K*(N^d)^K*∏i:Fin K, Y i ^r := by
                      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
                    _ ≤ _ := by
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
                          rw [←Real.rpow_mul_natCast (by linarith)]
                          gcongr) (by positivity))
                        (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by grind) _)
              obtain ⟨C₂,hC₂,hcorr⟩ := unselectedCorrection_first_subpower (δ/2 /2) (by linarith)
              refine ⟨C₂*C₁,mul_pos hC₂ hC₁,?_⟩
              intro eps S hS hfirst η u T hT Y hY W hWS hWB x w z hx hw hz hxw
              let N : ℝ := ((Ideal.span {u.val}).absNorm)
              let F : (∀i,T i)→ℂ := fun P=>∏i,
                W i ((P i).val.val.absNorm /Y i)* (P i).val.val.absNorm ^(z-1)*
                  continuedCompensatedLocal η u (P i).val (hT i _ (P i).property).1 x w z
                    (star (idealCoeff η (P i).val.val)* (P i).val.val.absNorm ^x)
                    ((P i).val.val.absNorm ^(-w))
              calc
                _ ≤ _ := by
                  apply Finset.sum_le_sum
                  intro P _
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right
                    (hcorr eps S hS hfirst _ η u x w z
                      (by linarith) (by linarith) (by linarith) hxw) (norm_nonneg _)
                _ = C₂*N^(δ/2 /2) *∑P: ∀i,T i,‖F P‖ := (Finset.mul_sum _ _ _).symm
                _ ≤ C₂*N^(δ/2 /2) *(C₁*N^(δ/2 /2)*∏i, Y i ^r) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact hmain η u T hT Y hY W hWS hWB x w z hx hw hz
                _ = C₂*C₁ *N^(δ/2)*∏i, Y i ^r := by
                  calc
                    _ = C₂*C₁ *(N^(δ/2 /2)*N^(δ/2 /2))*∏i, Y i ^r := by ring
                    _ = _ := by rw [show N^(δ/2 /2)*N^(δ/2 /2)=N^(δ/2) by
                        rw [←Real.rpow_add (by
                            dsimp [N]
                            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                              (Ideal.span_singleton_eq_bot.not.mpr u.property.1)))]
                        congr 1
                        ring]
          refine ⟨CL*CG,mul_pos hCL hCG,?_⟩
          intro η u hu T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz
          let N : ℝ := ((Ideal.span {u.val}:Ideal O).absNorm)
          have ht : ∀i P,P∈T i→CanonicalQuadraticSieve.Supported P.val ∧ (4:ℝ)≤P.val.absNorm := by
            intro i P hP
            exact ⟨outside_prime_supported S hS.bad P (hT i P hP),by exact_mod_cast hS.tail.norm_four P (hT i P hP)⟩
          let L : ℂ := star ((calibrationForSet S hmax).residueMonoid u.val)*
            (LFunction (fixedSourcePrincipal S hS.prime) (6*z)*HeckeOrigin.continued (rowCharacter S hS.prime u) w*
              HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x)
          let G : (∀i,T i)→ℂ := fun P=>continuedCorrection
            (markExclusions S (Finset.univ.image (fun i=>(P i).val)))
            (markedSourceExclusions S hS (Finset.univ.image (fun i=>(P i).val))) η u x w z*
            ∏i,W i ((P i).val.val.absNorm /Y i)* (P i).val.val.absNorm ^(z-1)*
              continuedCompensatedLocal η u (P i).val (ht i _ (P i).property).1 x w z
                (star (idealCoeff η (P i).val.val)* (P i).val.val.absNorm ^x)
                ((P i).val.val.absNorm ^(-w))
          have heq (P:∀i,T i) : calibratedTupleValue S hS hmax η u (fun i=>(P i).val)
              (fun i=>hT i _ (P i).property) W Y x w z=L*G P :=
            calibratedTupleValue_factor S hS hmax η u _ (hdis P) _ W Y x w z
          have hη : (η.modulus.absNorm:ℝ)^(δ/2)≤η.modulus.absNorm^δ :=
            Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one η) (by linarith)
          have hYP : 0≤∏i, Y i ^r := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _
          simp_rw [heq,norm_mul]
          rw [←Finset.mul_sum]
          calc
            _ ≤ _ :=
              mul_le_mul (hL η u hu x w z hxβ hw (by linarith)) (hG _ S hS hfirst η u T ht Y hY W hWS hWB x w z hx hw hz (by linarith)) (Finset.sum_nonneg fun _ _=>norm_nonneg _) (by positivity)
            _ ≤ CL*(η.modulus.absNorm:ℝ)^δ*N^(3/5+δ/2)*(3+|x.im|)^2*(3+|w.im|)^2 *
                (CG*N^(δ/2)*∏i, Y i ^r) := by gcongr
            _ = CL*CG *(η.modulus.absNorm:ℝ)^δ*N^(3/5+δ)*(∏i, Y i ^r)*(3+|x.im|)^2*(3+|w.im|)^2 := by
              calc
                _ = CL*CG *(η.modulus.absNorm:ℝ)^δ*(N^(3/5+δ/2)*N^(δ/2))*(∏i, Y i ^r)*(3+|x.im|)^2*(3+|w.im|)^2 := by ring
                _ = _ := by rw [show N^(3/5+δ/2)*N^(δ/2)=N^(3/5+δ) by
                    rw [←Real.rpow_add (by
                        dsimp [N]
                        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                          (Ideal.span_singleton_eq_bot.not.mpr u.property.1)))]
                    congr 1
                    ring]
      let A : ℝ := ProbeSelectedPrimeSums.annularPower 1 2 (3/5+δ-r)
      have hA : 0<A := by
        have hh := le_max_left ((1:ℝ)^(3/5+δ-r)) ((2:ℝ)^(3/5+δ-r))
        rw [Real.one_rpow] at hh
        simpa only [A,ProbeSelectedPrimeSums.annularPower,Real.one_rpow] using lt_of_lt_of_le zero_lt_one hh
      refine ⟨256*C*A,by positivity,?_⟩
      intro η U hU R hR T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz
      let F : FreeRow→ℝ := fun u=>∑P: ∀i,T i,‖calibratedTupleValue S hS hmax η u (fun i=>(P i).val)
        (fun i=>hT i _ (P i).property) W Y x w z‖
      let D : ℝ := C*η.modulus.absNorm^δ*(∏i, Y i ^r)*(3+|x.im|)^2*(3+|w.im|)^2
      have hYP : 0≤∏i, Y i ^r := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _
      have hF (u : FreeRow) (hu : u∈R) : F u≤D* (Ideal.span {u.val}).absNorm ^(3/5+δ) := by
        apply (hmain η u (hR u hu).1 T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz).trans_eq
        ring
      have heq (u : FreeRow) :
          ∑P: ∀i,T i,‖frequencyWeight z ⟨u.val,u.property.1⟩*
            calibratedTupleValue S hS hmax η u (fun i=>(P i).val)
              (fun i=>hT i _ (P i).property) W Y x w z‖ =
          ‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u := by
        simp only [norm_mul,Finset.mul_sum,F]
      simp_rw [heq]
      apply (dyadic_weighted_rows (3/5+δ) r D U (by positivity) hU R (fun u hu=>(hR u hu).2) F hF z hz).trans_eq
      rw [show 1+(3/5+δ)-r=8/5+δ-r by ring]
      ring
  obtain ⟨D,hDp,hP⟩ := source_profile_integral_bound W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    σ σ r r υ υ (by linarith)
  refine ⟨D*C,mul_pos hDp hC,?_⟩
  intro η U hU R hR T hT hdis Y hY W hWS hWB X Y0 Z hX hY0 hZ
  let A : ℝ := C*(η.modulus.absNorm:ℝ)^δ*U^(8/5+δ-r)* ∏i, Y i ^r
  have hYP : 0≤∏i, Y i ^r := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _
  have hA : 0≤A := by positivity
  have hbnd (p : HeightSpace) : physicalDyadNorm S hS hmax η R T hT W Y
      ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)
      ≤A*(3+|p.1.1|)^2*(3+|p.2|)^2 := by
    simpa only [A,physicalDyadNorm,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add] using hD η U hU R hR T hT hdis Y hY W hWS hWB
            ((σ:ℂ)+p.1.1*Complex.I) ((υ:ℂ)+p.2*Complex.I) ((r:ℂ)+p.1.2*Complex.I)
            (by simpa using hσ) (by simpa using hσβ) (by simpa using hυ) (by simp)
  obtain ⟨hi,hb⟩ := hP σ ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ υ ⟨le_rfl,le_rfl⟩
    X Y0 Z hX hY0 hZ A hA _
    (by
        unfold physicalDyadNorm
        simp_rw [norm_mul,frequencyWeight_ideal_norm]
        simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
          Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
        convert Finset.aestronglyMeasurable_sum R (fun u hu=>
          Finset.aestronglyMeasurable_sum (Finset.univ : Finset (∀i,T i)) (fun P hP=>
            (calibratedTupleValue_onLines_aestronglyMeasurable S hS hmax η u
              (fun i=>(P i).val) (fun i=>hT i (P i).val (P i).property) W Y σ υ r heightMeasure).norm.const_mul
                ((Ideal.span {u.val}).absNorm ^(-r)))) using 1
        ext p
        simp only [Finset.sum_apply])
    (fun p=>physicalDyadNorm_nonneg S hS hmax η R T hT W Y _ _ _) hbnd
  refine ⟨hi,hb.trans_eq ?_⟩
  ring
