module

public import OAI.NumberTheory.DirichletL.PrimeRows.ExhaustivePartition
public import OAI.NumberTheory.DirichletL.Detector.CanonicalPhysicalRows
public import OAI.NumberTheory.DirichletL.PrimeRows.PhysicalSmallTail

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open Set HeckeFamily HeckeInverseAmplification ProbePhysical CompletedGauss CanonicalQuadraticSieve

section
variable {K : ℕ} (S : HeckeIdeals)

section
variable (hmax : ∀P∈S,P.IsMaximal) (η : Character) (T : Fin K→Finset PrimeIdeal)
  (hT : ∀i P,P∈T i→Supported P.val) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ) (W0 W1 : 𝒮ℂ)
  (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Icc a0 b0)
  (hW1 : Function.support W1⊆Icc a1 b1) (X Y Z : ℝ)

def physicalRowValue (u : FreeRow) : ℂ :=
  ∑P : (∀i,T i),(∏i,W i (𝒩 (P i).val.val/Yp i))*
    rowIntegral η S (calibrationForSet S hmax) (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z u

include hT ha0 ha1 hW0 hW1 in
theorem physicalRowValue_summable (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Summable <| physicalRowValue S hmax η T W Yp W0 W1 X Y Z := by
  have hs (P : ∀i,T i) : Summable fun u : FreeRow=>
      (∏i,W i (𝒩 (P i).val.val/Yp i))*
        rowIntegral η S (calibrationForSet S hmax) (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z u :=
    rowIntegral_summable η S _ _ (fun i=>supported_primaryGenerator_ne_zero _ <| hT i _ (P i).property)
      W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ |>.mul_left _
  have hh (F : Finset (∀i,T i)) : Summable fun u : FreeRow=>∑P∈F,
      (∏i,W i (𝒩 (P i).val.val/Yp i))*
        rowIntegral η S (calibrationForSet S hmax) (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z u := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert P F hP ih => simpa only [Finset.sum_insert hP] using hs P |>.add ih
  exact hh Finset.univ

end

theorem canonical_physical_probe_partition (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→Supported P.val)
    (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z L U : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (hL : 1≤L) (hLU : L≤U) :
    compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
      (fun i=>canonicalSlotSupport <| T i) W Yp X Y Z=
      (∑P : (∀i,T i),(∏i,W i (𝒩 (P i).val.val/Yp i))*
        principalRowIntegral η S (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z)+
      ((∑n∈smallDyadicIndices L,finitePhysicalRows S hmax η (smallDyadicRows L n) T W Yp W0 W1 X Y Z)+
        finitePhysicalRows S hmax η (rowBand L U) T W Yp W0 W1 X Y Z+
        (∑'n : ℕ,finitePhysicalRows S hmax η (dyadicRows U n) T W Yp W0 W1 X Y Z)) := by
  let f := physicalRowValue S hmax η T W Yp W0 W1 X Y Z
  have hf := physicalRowValue_summable S hmax η T hT W Yp W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  rw [compensatedPhysicalProbe_eq_canonical_rows η S hmax hS.prime hS.bad ((by simp [fixedBadPrimes] : fixedBadPrimes.Nonempty).mono hS.bad) T hT W Yp
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ]
  change (∑'u,f u)=_
  rw [hf.tsum_eq_add_tsum_ite principalFreeRow]
  have heq : (fun u : FreeRow=>if u=principalFreeRow then 0 else f u)=
      (fun u : FreeRow=>if u.val=1 then 0 else f u) := by
    funext u
    simp only [show u=principalFreeRow ↔ u.val=1 by
      constructor
      · intro h;subst u;rfl
      · intro h;exact Subtype.ext h]
  rw [heq,nonprincipal_rows_partition L U hL hLU f hf]
  congr 1
  · dsimp [f,physicalRowValue]
    simp only [rowIntegral_principal]

end

theorem canonical_small_original_tail (K : ℕ) (e δ a b B : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1/2)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (7/8:ℝ)≤HeckeZeroSupremum.beta)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z →
      ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → (∑i,length i)=(1/6:ℝ) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      ‖finitePhysicalRows S hmax η (rowBand 1 (Z ^ᵣ (1/100))) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z‖
      ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) := by
  obtain ⟨C,hC,hmain⟩ := small_original_physical_tail K e δ a b B he he' hδ hδ' ha hb hB hβ
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  refine ⟨C,hC,?_⟩
  intro η Z hZ T hT hdis length hl0 hl W hWS hWB
  let L := Z ^ᵣ (1/100)
  have hrows (n : ℕ) (hn : n∈smallDyadicIndices L) (u : FreeRow) (hu : u∈smallDyadicRows L n) :
      u.val≠1 ∧ (2:ℝ)^n≤𝒩 (⟮u.val⟯:HeckeIdeal) ∧
        𝒩 (⟮u.val⟯:HeckeIdeal)≤2*(2:ℝ)^n := by
    have hh := mem_dyadicRows.mp (mem_smallDyadicRows.mp hu).1
    exact ⟨hh.1,by simpa only [one_mul,rowNorm] using hh.2.1,by simpa only [one_mul,rowNorm] using hh.2.2.le⟩
  have hbnd := hmain η Z hZ (smallDyadicIndices L) (fun n hn=>mem_smallDyadicIndices.mp hn)
    (smallDyadicRows L) hrows T hT hdis length hl0 hl W hWS hWB
  have heq := sum_small_dyadicRows L <| physicalRowValue S hmax η T W (fun i=>Z^length i) W0 W1
    (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z
  change finitePhysicalRows S hmax η (rowBand 1 L) T W (fun i=>Z^length i) W0 W1
    (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z=
    ∑n∈smallDyadicIndices L,finitePhysicalRows S hmax η (smallDyadicRows L n) T W (fun i=>Z^length i) W0 W1
      (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z at heq
  rw [heq]
  exact norm_sum_le _ _ |>.trans hbnd

theorem canonical_large_original_tail (K : ℕ) (δ a b B ζ saving : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1) (hζ : 0<ζ)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z →
      ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → (∑i,length i)=(1/6:ℝ) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      Summable (fun n=>finitePhysicalRows S hmax η (dyadicRows (Z^((13/16:ℝ)+ζ)) n) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z) ∧
      (∑'n,‖finitePhysicalRows S hmax η (dyadicRows (Z^((13/16:ℝ)+ζ)) n) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z‖)
      ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) := by
  obtain ⟨C,hC,hmain⟩ := large_original_physical_tail K δ a b B ζ saving hδ hδ' hζ ha hb hB
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  refine ⟨C,hC,?_⟩
  intro η Z hZ T hT hdis length hl0 hl W hWS hWB
  apply hmain η Z hZ (dyadicRows <| Z^((13/16:ℝ)+ζ)) _ T hT hdis length hl0 hl W hWS hWB
  intro n u hu
  have hh := mem_dyadicRows.mp hu
  exact ⟨hh.1,hh.2.1,hh.2.2.le⟩

def principalPhysicalPool {K : ℕ} (η : Character) (S : HeckeIdeals)
    (T : Fin K→Finset PrimeIdeal) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ)
    (W0 W1 : 𝒮ℂ) (X Y Z : ℝ) : ℂ :=
  ∑P : (∀i,T i),(∏i,W i (𝒩 (P i).val.val/Yp i))*
    principalRowIntegral η S (fun i=>primaryGenerator (P i).val.val) W0 W1 X Y Z

theorem canonical_probe_minus_central (K : ℕ) (e δ a b B ζ saving : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1/2) (hζ : 0<ζ)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (7/8:ℝ)≤HeckeZeroSupremum.beta)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z →
      ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → (∑i,length i)=(1/6:ℝ) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
          (fun i=>canonicalSlotSupport <| T i) W (fun i=>Z^length i) (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z-
        principalPhysicalPool η S T W (fun i=>Z^length i) W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z-
        finitePhysicalRows S hmax η (rowBand (Z ^ᵣ (1/100)) <| Z^((13/16:ℝ)+ζ)) T W (fun i=>Z^length i)
          W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z‖≤
        C*(η.modulus.absNorm:ℝ)^δ*(Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+Z^(-saving)) := by
  obtain ⟨Cs,hCs,hs⟩ := canonical_small_original_tail K e δ a b B he he' hδ hδ' ha hb hB hβ
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  obtain ⟨Cl,hCl,hl⟩ := canonical_large_original_tail K δ a b B ζ saving hδ (by linarith) hζ ha hb hB
    S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  refine ⟨Cs+Cl,add_pos hCs hCl,?_⟩
  intro η Z hZ T hT hdis length hl0 hlength W hWS hWB
  have hZ0 : 0<Z := lt_of_lt_of_le zero_lt_one hZ
  have hdec := canonical_physical_probe_partition S hS hmax η T
    (fun i P hP=>outside_prime_supported S hS.bad P <| hT i P hP) W (fun i=>Z^length i) W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z
    (Z ^ᵣ (1/100)) (Z^((13/16:ℝ)+ζ)) (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
    (Real.one_le_rpow hZ <| by norm_num) <| Real.rpow_le_rpow_of_exponent_le hZ <| by linarith
  have hs' := hs η Z hZ T hT hdis length hl0 hlength W hWS hWB
  have hl' := hl η Z hZ T hT hdis length hl0 hlength W hWS hWB
  have hsmall : (∑n∈smallDyadicIndices (Z ^ᵣ (1/100)),finitePhysicalRows S hmax η (smallDyadicRows (Z ^ᵣ (1/100)) n)
      T W (fun i=>Z^length i) W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z)=
      finitePhysicalRows S hmax η (rowBand 1 (Z ^ᵣ (1/100))) T W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z :=
    sum_small_dyadicRows (Z ^ᵣ (1/100)) (physicalRowValue S hmax η T W (fun i=>Z^length i) W0 W1
      (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z) |>.symm
  rw [hsmall] at hdec
  rw [hdec]
  have heq : principalPhysicalPool η S T W (fun i=>Z^length i) W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z=
      ∑P : (∀i,T i),(∏i,W i (𝒩 (P i).val.val/Z^length i))*
        principalRowIntegral η S (fun i=>primaryGenerator (P i).val.val) W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z := rfl
  rw [←heq,add_sub_cancel_left]
  rw [show ∀a b c : ℂ,a+b+c-b=a+c from fun a b c=>by ring]
  apply norm_add_le _ _ |>.trans
  apply add_le_add hs' (norm_tsum_le_tsum_norm hl'.1.norm |>.trans hl'.2) |>.trans
  calc
    _ ≤ (Cs+Cl)*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+
        (Cs+Cl)*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) := by gcongr <;> linarith
    _ = _ := by ring

end OAI.SevenEighths.ProbeHighRowFamily
