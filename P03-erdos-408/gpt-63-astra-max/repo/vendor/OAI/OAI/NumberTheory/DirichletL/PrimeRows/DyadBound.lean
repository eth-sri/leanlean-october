module

public import OAI.NumberTheory.DirichletL.PrimeRows.TupleGrowth
public import OAI.NumberTheory.DirichletL.PrimeRows.WeightedTuple
public import OAI.NumberTheory.DirichletL.PrimeRows.TupleBound

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem calibrated_scalar_growth (e δ : ℝ) (he : 0<e) (he' : e<1/1000)
    (hδ : 0<δ) (hδ' : δ≤1) (S : HeckeIdeals) (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 → ∀(x w z : ℂ),
      HeckeZeroSupremum.beta+8*e≤x.re → (1/2:ℝ)≤w.re → (17/50:ℝ)≤z.re →
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        (LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
          HeckeOrigin.continued (rowCharacter S hS.prime u) w*
          HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS.prime) x)‖≤
        C*(η.modulus.absNorm:ℝ)^δ*𝒩 (⟮u.val⟯:HeckeIdeal)^(3/5+δ)*
          (3+|x.im|)^2*(3+|w.im|)^2 := by
  obtain ⟨Cn,hCn,hn⟩ := calibrated_numerator_positive_growth (1/2) (δ/2) (by norm_num) (by linarith) S hS hmax
  obtain ⟨Cr,hCr,hr⟩ := targetRow_reciprocal_growth e (δ/2) he he' (by linarith) (by linarith) S hS.prime
  let B := HeckeReciprocalBound.bound 2
  have hB : 0≤B := tsum_nonneg fun _=>norm_nonneg _
  refine ⟨(1+B)*Cn*Cr,by positivity,?_⟩
  intro η u hu x w z hx hw hz
  let N := 𝒩 (⟮u.val⟯:HeckeIdeal)
  have hN : 0<N := by
    dsimp [N]
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr u.property.1
  have hn' := hn u hu w hw
  have hr' := hr η u x hx
  have hz' : ‖LFunction (fixedSourcePrincipal S hS.prime) <| 6*z‖≤1+B := by
    apply HeckeStripActual.LFunction_norm_le _ (by norm_num : (1:ℝ)<2) (s:=6*z) ?_ |>.trans
    · linarith
    · norm_num [Complex.mul_re];linarith
  have hη : (η.modulus.absNorm:ℝ)^(δ/2)≤(η.modulus.absNorm:ℝ)^δ :=
    Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one η) <| by linarith
  have he : star (calibrationForSet S hmax |>.residueMonoid u.val)*
      (LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
        HeckeOrigin.continued (rowCharacter S hS.prime u) w*
        HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS.prime) x)=
      LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
      (star (calibrationForSet S hmax |>.residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS.prime u) w)*
      HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS.prime) x := by ring
  rw [he,norm_mul,norm_mul]
  calc
    _ ≤ (1+B)*(Cn*N^(3/5+δ/2)*(3+|w.im|)^2)*
        (Cr*(η.modulus.absNorm:ℝ)^(δ/2)*N^(δ/2)*(3+|x.im|)^2) := by
      gcongr <;> linarith
    _ ≤ (1+B)*(Cn*N^(3/5+δ/2)*(3+|w.im|)^2)*
        (Cr*(η.modulus.absNorm:ℝ)^δ*N^(δ/2)*(3+|x.im|)^2) := by gcongr
    _ = _ := by
      have hp : N^(3/5+δ/2)*N^(δ/2)=N^(3/5+δ) := by
        rw [←Real.rpow_add hN]
        congr 1
        ring
      grind

theorem calibrated_physical_tuple_sum (K : ℕ) (e δ a b r B : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1)
    (ha : 0<a) (hb : 0<b) (hr : (17/50:ℝ)≤r) (hB : 0≤B)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀(Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ),
      (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) →
      ∀(x w z : ℂ),(7/8:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →
      (1/2:ℝ)≤w.re → z.re=r →
      (∑P:(∀i,T i),‖calibratedTupleValue S hS hmax η u (fun i=>P i |>.val)
        (fun i=>hT i (P i).val (P i).property) W Y x w z‖)≤
      C*(η.modulus.absNorm:ℝ)^δ*𝒩 (⟮u.val⟯:HeckeIdeal)^(3/5+δ)*
        (∏i,Y i^r)*(3+|x.im|)^2*(3+|w.im|)^2 := by
  obtain ⟨CL,hCL,hL⟩ := calibrated_scalar_growth e (δ/2) he he' (by linarith) (by linarith) S hS hmax
  obtain ⟨CG,hCG,hG⟩ := continued_selected_tuple_with_correction K (δ/2) a b r B (by linarith) ha hb hr hB
  refine ⟨CL*CG,mul_pos hCL hCG,?_⟩
  intro η u hu T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz
  let N := 𝒩 (⟮u.val⟯:HeckeIdeal)
  have hN : 0<N := by
    dsimp [N]
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr u.property.1
  have ht : ∀i P,P∈T i→CanonicalQuadraticSieve.Supported P.val ∧ (4:ℝ)≤P.val.absNorm := fun i P hP => ⟨outside_prime_supported S hS.bad P <| hT i P hP,by exact_mod_cast hS.tail.norm_four P <| hT i P hP⟩
  let L := star (calibrationForSet S hmax |>.residueMonoid u.val)*
    (LFunction (fixedSourcePrincipal S hS.prime) (6*z)*HeckeOrigin.continued (rowCharacter S hS.prime u) w*
      HeckeReciprocal.reciprocal (targetRow η u |>.excludePrimes S hS.prime) x)
  let G : (∀i,T i)→ℂ := fun P=>continuedCorrection
    (markExclusions S <| Finset.univ.image fun i=>P i |>.val)
    (markedSourceExclusions S hS <| Finset.univ.image fun i=>P i |>.val) η u x w z*
    ∏i,W i ((P i |>.val.val.absNorm:ℝ)/Y i)*(P i |>.val.val.absNorm:ℂ)^(z-1)*
      continuedCompensatedLocal η u (P i).val (ht i (P i).val (P i).property).1 x w z
        (star (idealCoeff η (P i).val.val)*(P i |>.val.val.absNorm:ℂ)^x)
        ((P i |>.val.val.absNorm:ℂ)^(-w))
  have heq (P:∀i,T i) : calibratedTupleValue S hS hmax η u (fun i=>P i |>.val)
      (fun i=>hT i (P i).val (P i).property) W Y x w z=L*G P :=
    calibratedTupleValue_factor S hS hmax η u _ (hdis P) _ W Y x w z
  have hLb :=
    hL η u hu x w z hxβ hw <| by rw [hz];exact hr
  have hGb :=
    hG (1/4) S hS hfirst η u T ht Y hY W hWS hWB x w z hx hw hz <| by linarith
  have hη : (η.modulus.absNorm:ℝ)^(δ/2)≤(η.modulus.absNorm:ℝ)^δ :=
    Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one η) <| by linarith
  have hYP : 0≤∏i,Y i^r := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _
  simp_rw [heq,norm_mul]
  rw [←Finset.mul_sum]
  calc
    _ ≤ CL*(η.modulus.absNorm:ℝ)^δ*N^(3/5+δ/2)*(3+|x.im|)^2*(3+|w.im|)^2*
        (CG*N^(δ/2)*∏i,Y i^r) :=
      le_trans (mul_le_mul hLb hGb (Finset.sum_nonneg fun _ _=>norm_nonneg _) <| by positivity) <| by gcongr
    _ = _ := by
      trans CL*CG*(η.modulus.absNorm:ℝ)^δ*(N^(3/5+δ/2)*N^(δ/2))*(∏i,Y i^r)*(3+|x.im|)^2*(3+|w.im|)^2
      · ring
      · rw [show N^(3/5+δ/2)*N^(δ/2)=N^(3/5+δ) by
          rw [←Real.rpow_add hN]
          congr 1
          ring]

open ActualEisensteinCubic

lemma freeRow_count (R : Finset FreeRow) (H : ℝ) (hH : 1≤H)
    (hR : ∀u∈R,𝒩 (⟮u.val⟯:HeckeIdeal)≤H) :
    (R.card:ℝ)≤128*H := by
  have hc := DescentFiberCost.finite_element_count_real (R.image Subtype.val) H hH <| by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact hR u hu
  rw [Finset.card_image_of_injective R Subtype.val_injective] at hc
  exact hc

lemma frequencyWeight_ideal_norm (z : ℂ) (u : FreeRow) :
    ‖frequencyWeight z ⟨u.val,u.property.1⟩‖=
      𝒩 (⟮u.val⟯:HeckeIdeal)^(-z.re) := by
  have hN : (0:ℝ)<𝒩 (⟮u.val⟯:HeckeIdeal) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr u.property.1
  unfold frequencyWeight elementNorm
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hN,Complex.neg_re]

lemma dyadic_weighted_rows (a r C U : ℝ) (hC : 0≤C) (hU : 1≤U)
    (R : Finset FreeRow)
    (hR : ∀u∈R,U≤𝒩 (⟮u.val⟯:HeckeIdeal) ∧
      𝒩 (⟮u.val⟯:HeckeIdeal)≤2*U)
    (F : FreeRow→ℝ) (hF : ∀u∈R,F u≤C*𝒩 (⟮u.val⟯:HeckeIdeal)^a)
    (z : ℂ) (hz : z.re=r) :
    (∑u∈R,‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u)≤
      256*C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(1+a-r) := by
  have hU0 : 0<U := by linarith
  have hcard : (R.card:ℝ)≤256*U := by
    have hc := freeRow_count R (2*U) (by linarith) fun u hu=>hR u hu |>.2
    linarith
  have hA := ProbeSelectedPrimeSums.annularPower_nonneg 1 2 (a-r) <| by norm_num
  calc
    _ ≤ ∑u∈R,C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(a-r) := by
      apply Finset.sum_le_sum
      intro u hu
      have hN := hU0.trans_le (hR u hu).1
      rw [frequencyWeight_ideal_norm,hz]
      calc
        _ ≤ 𝒩 (⟮u.val⟯:HeckeIdeal)^(-r)*
            (C*𝒩 (⟮u.val⟯:HeckeIdeal)^a) :=
          mul_le_mul_of_nonneg_left (hF u hu) <| Real.rpow_nonneg hN.le _
        _ = C*𝒩 (⟮u.val⟯:HeckeIdeal)^(a-r) := by
          rw [show a-r=(-r)+a by ring,Real.rpow_add hN]
          ring
        _ ≤ _ := by
          have hb := ProbeSelectedPrimeSums.annular_rpow 1 2 U
            𝒩 (⟮u.val⟯:HeckeIdeal) (a-r) (by norm_num) (by norm_num) hU0
            (by simpa using hR u hu |>.1) (hR u hu).2
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hC
    _ = (R.card:ℝ)*(C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(a-r)) := by simp
    _ ≤ 256*U*(C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(a-r)) :=
      mul_le_mul_of_nonneg_right hcard <| by positivity
    _ = _ := by
      have hp : U*U^(a-r)=U^(1+a-r) := by
        rw [show 1+a-r=1+(a-r) by ring,Real.rpow_add hU0,Real.rpow_one]
      calc
        _ = 256*C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*(U*U^(a-r)) := by ring
        _ = _ := by rw [hp]

theorem calibrated_physical_row_dyad (K : ℕ) (e δ a b r B : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1)
    (ha : 0<a) (hb : 0<b) (hr : (17/50:ℝ)≤r) (hB : 0≤B)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (U : ℝ),1≤U → ∀R : Finset FreeRow,
      (∀u∈R,u.val≠1 ∧ U≤𝒩 (⟮u.val⟯:HeckeIdeal) ∧
        𝒩 (⟮u.val⟯:HeckeIdeal)≤2*U) →
      ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀(Y : Fin K→ℝ), (∀i,1≤Y i) → ∀(W : Fin K→ℝ→ℂ),
      (∀i,Function.support (W i)⊆Set.Icc a b) → (∀i y,‖W i y‖≤B) →
      ∀(x w z : ℂ),(7/8:ℝ)≤x.re → HeckeZeroSupremum.beta+8*e≤x.re →
      (1/2:ℝ)≤w.re → z.re=r →
      (∑u∈R,∑P:(∀i,T i),‖frequencyWeight z ⟨u.val,u.property.1⟩*
        calibratedTupleValue S hS hmax η u (fun i=>P i |>.val)
          (fun i=>hT i (P i).val (P i).property) W Y x w z‖)≤
      C*(η.modulus.absNorm:ℝ)^δ*U^(8/5+δ-r)*
        (∏i,Y i^r)*(3+|x.im|)^2*(3+|w.im|)^2 := by
  obtain ⟨C,hC,hmain⟩ := calibrated_physical_tuple_sum K e δ a b r B he he' hδ hδ' ha hb hr hB S hS hmax hfirst
  let A := ProbeSelectedPrimeSums.annularPower 1 2 <| 3/5+δ-r
  have hA : 0<A := by
    have hh := le_max_left ((1:ℝ)^(3/5+δ-r)) <| (2:ℝ)^(3/5+δ-r)
    rw [Real.one_rpow] at hh
    simpa only [A,ProbeSelectedPrimeSums.annularPower,Real.one_rpow] using (lt_of_lt_of_le zero_lt_one hh)
  refine ⟨256*C*A,by positivity,?_⟩
  intro η U hU R hR T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz
  let F := fun u=>∑P:(∀i,T i),‖calibratedTupleValue S hS hmax η u (fun i=>P i |>.val)
    (fun i=>hT i (P i).val (P i).property) W Y x w z‖
  let D := C*(η.modulus.absNorm:ℝ)^δ*(∏i,Y i^r)*(3+|x.im|)^2*(3+|w.im|)^2
  have hYP : 0≤∏i,Y i^r := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (by linarith [hY i]) _
  have hD : 0≤D := by dsimp [D];positivity
  have hF (u : FreeRow) (hu : u∈R) : F u≤D*𝒩 (⟮u.val⟯:HeckeIdeal)^(3/5+δ) := by
    apply hmain η u (hR u hu).1 T hT hdis Y hY W hWS hWB x w z hx hxβ hw hz |>.trans_eq
    dsimp [D]
    ring
  have heq (u : FreeRow) :
      (∑P:(∀i,T i),‖frequencyWeight z ⟨u.val,u.property.1⟩*
        calibratedTupleValue S hS hmax η u (fun i=>P i |>.val)
          (fun i=>hT i (P i).val (P i).property) W Y x w z‖)=
      ‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u := by
    simp only [norm_mul,Finset.mul_sum,F]
  simp_rw [heq]
  apply dyadic_weighted_rows (3/5+δ) r D U hD hU R (fun u hu=>hR u hu |>.2) F hF z hz |>.trans_eq
  rw [show (1:ℝ)+(3/5+δ)-r=8/5+δ-r by ring]
  dsimp [D]
  ring

end OAI.SevenEighths.ProbeHighRowFamily
