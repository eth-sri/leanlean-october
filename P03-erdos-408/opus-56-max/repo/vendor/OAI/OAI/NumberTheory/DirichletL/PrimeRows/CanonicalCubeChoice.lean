module

public import OAI.NumberTheory.DirichletL.PrimeRows.CanonicalCubeBins

public section

namespace OAI

open Set

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

variable {ι : Type*} [Fintype ι]

theorem canonical_probe_exists_cube (K : ℕ) (e δ a b B ζ saving τ : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1/2) (hζ : 0<ζ) (hζ' : ζ≤1/48) (hτ : 0<τ)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (7/8:ℝ)≤HeckeZeroSupremum.beta)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∃n : ℕ,0<n ∧ ∀(η : Character) (Z : ℝ),1≤Z → 2<Z^τ →
      ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) →
      (∀j P,P∈T j → (P.val.absNorm:ℝ)≤b*Z^ length j) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      ∀ψ : FreeRow→ι→Character,∃idx grid : FreeRow→ℕ,
      (∀u,1 ≤ idx u ∧ idx u ≤ n ∧ grid u ≤ ⌊(49/100:ℝ)/e⌋₊ ∧
        ((3*idx u+1:ℕ):ℝ)*Z^τ+Z^τ/2≤(3*idx u+2:ℕ)*Z^τ) ∧
      (∀u, let a : ℝ := 51/100+e*grid u
        (51/100:ℝ)≤a ∧ a≤1 ∧
        a≤detectorMaximum (sourceDetectorFamily S hS.prime η u (ψ u)) (3*idx u*Z^τ) ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (ψ u)) (3*idx u*Z^τ)<a+e ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (ψ u)) (3*(idx u+1:ℕ)*Z^τ)<a+2*e ∧
        (51/100<a → ∃j s,LFunction (sourceDetectorFamily S hS.prime η u (ψ u) j) s=0 ∧
          ¬((sourceDetectorFamily S hS.prime η u (ψ u) j).residue=1 ∧ s=1) ∧
          a≤s.re ∧ s.re<a+e ∧ |s.im|≤3*idx u*Z^τ)) ∧
      let alpha : FreeRow→ℝ := fun u=>51/100+e*grid u
      let H : FreeRow→ℝ := fun u=>(3*idx u+1:ℕ)*Z^τ
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
          (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^ length i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z-
        principalPhysicalPool η S T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z-
        finiteCentralCubeRows S hS hmax η (rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))) T hT W (fun i=>Z^ length i)
          W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z e alpha H‖≤
        C*(η.modulus.absNorm:ℝ)^2*(Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+Z^(-saving)) := by
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → (∀j P,P∈T j → (P.val.absNorm:ℝ)≤b*Z^ length j) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → ∀(alpha base H : FreeRow→ℝ) (idx : FreeRow→ℕ) (ψ : FreeRow→ι→Character), (∀u∈rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ)), (51/100:ℝ)≤alpha u ∧ alpha u≤1 ∧ 2<base u ∧ Z^τ≤H u ∧ H u≤(3*idx u+2:ℕ)*base u ∧ detectorMaximum (sourceDetectorFamily S hS.prime η u (ψ u)) (3*(idx u+1:ℕ)*base u)<alpha u+2*e) → ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^ length i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- principalPhysicalPool η S T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- finiteCentralCubeRows S hS hmax η (rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z e alpha H‖≤ C*(η.modulus.absNorm:ℝ)^2*(Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+Z^(-saving)) by
      obtain ⟨C0,hC0,h0⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^ length i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- principalPhysicalPool η S T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- finitePhysicalRows S hmax η (rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤ C*(η.modulus.absNorm:ℝ)^δ*(Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+Z^(-saving)) by
          have hfirst : FirstTail (1/4) S := (hfirst.mono_parameter (by linarith))
          obtain ⟨Cs,hCs,hs⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → ‖finitePhysicalRows S hmax η (rowBand 1 (Z^(1/100:ℝ))) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖ ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) by
              obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀F : Finset ℕ, (∀n∈F,(2:ℝ)^n≤Z^(1/100:ℝ)) → ∀R : ℕ→Finset FreeRow, (∀n∈F,∀u∈R n,u.val≠1 ∧ (2:ℝ)^n≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*(2:ℝ)^n) → ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → ∑n∈F,‖finitePhysicalRows S hmax η (R n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖ ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) by
                  obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀F : Finset ℕ, (∀n∈F,(2:ℝ)^n≤Z^(1/100:ℝ)) → ∀R : ℕ→Finset FreeRow, (∀n∈F,∀u∈R n,u.val≠1 ∧ (2:ℝ)^n≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*(2:ℝ)^n) → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → ∑n∈F,absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z (HeckeZeroSupremum.beta+8*e) (1/2) (17/50) ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) by
                      obtain ⟨C,hC,hmain⟩ := calibrated_physical_dyad_integral K e δ a b (17/50) B
                        (HeckeZeroSupremum.beta+8*e) (1/2) he he' hδ (by linarith) ha hb le_rfl hB
                        (by linarith) le_rfl le_rfl S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
                      obtain ⟨D,hD,hsmall⟩ := show ∃C : ℝ,0<C ∧ ∀H : ℝ,0<H → ∀F : Finset ℕ, (∀n∈F,(2:ℝ)^n≤H) → ∑n∈F,((2:ℝ)^n)^(2:ℝ) ≤C*H^(2:ℝ) by
                          obtain ⟨C,hC,hmain⟩ := CompletedDyadic.kernel_sum_bound 2 3 (by norm_num) (by norm_num)
                          refine ⟨8*C,by positivity,?_⟩
                          intro H hH F hF
                          obtain ⟨hs,hb⟩ := hmain H⁻¹ (inv_pos.mpr hH)
                          have hpoint (n : ℕ) (hn : n∈F) : (2^n)^(2:ℝ)≤8*CompletedDyadic.kernelTerm H⁻¹ 2 3 n := by
                            have hd : 0<1+H⁻¹*(2:ℝ)^n := by positivity
                            have hu : H⁻¹*(2:ℝ)^n≤1 := by
                              rw [mul_comm,←div_eq_mul_inv]
                              exact (div_le_one hH).mpr (hF n hn)
                            have hh : (1+H⁻¹*(2:ℝ)^n)^3≤(2:ℝ)^3 := pow_le_pow_left₀ hd.le (by linarith) 3
                            unfold CompletedDyadic.kernelTerm
                            norm_num only [Real.rpow_natCast,Real.rpow_ofNat]
                            rw [←mul_div_assoc]
                            apply (le_div_iff₀ (pow_pos hd 3)).mpr
                            nlinarith
                          calc
                            _ ≤ _ := Finset.sum_le_sum hpoint
                            _ = _ := (Finset.mul_sum _ _ _).symm
                            _ ≤ _ :=
                              mul_le_mul_of_nonneg_left (hs.sum_le_tsum F (fun n _=>by unfold CompletedDyadic.kernelTerm;positivity)) (by norm_num)
                            _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
                            _ = _ := by rw [Real.inv_rpow hH.le,Real.rpow_neg hH.le,inv_inv];ring
                      refine ⟨C*D,mul_pos hC hD,?_⟩
                      intro η Z hZ F hF R hR T hT hdis length hl0 hl W hWS hWB
                      have hZ0 := lt_of_lt_of_le zero_lt_one hZ
                      have hYp (i : Fin K) : 1≤Z^ length i := Real.one_le_rpow hZ (hl0 i)
                      let A : ℝ := C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e)
                      have hA : 0≤A := by positivity
                      have hbnd (n : ℕ) (hn : n∈F) :
                          absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1
                            (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z (HeckeZeroSupremum.beta+8*e) (1/2) (17/50)
                          ≤A*((2:ℝ)^n)^(2:ℝ) := by
                        have hUn : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
                        have hpow : ((2:ℝ)^n)^(8/5+δ-(17/50:ℝ))≤((2:ℝ)^n)^(2:ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le hUn (by linarith)
                        have hscale := show (∏i,(Z^ length i)^(17/50:ℝ))* ((Z^(17/48:ℝ))^(1/2-(17/50:ℝ))*Z^(HeckeZeroSupremum.beta+8*e+(17/50:ℝ)-1)* (Z^(23/48:ℝ))^((1/2:ℝ)-1))=Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e) by
                            rw [physical_scale_power Z hZ0,hl]
                            congr 1
                            ring
                        calc
                          _ ≤ C*(η.modulus.absNorm:ℝ)^δ *((2:ℝ)^n)^(8/5+δ-(17/50:ℝ))*
                              Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e) := by
                            apply ((hmain η ((2:ℝ)^n) hUn (R n) (hR n hn) T hT hdis (fun i=>Z^ length i) hYp
                                  W hWS hWB (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z
                                  (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0).2).trans_eq
                            rw [←hscale]
                            ring
                          _ ≤ C*(η.modulus.absNorm:ℝ)^δ *((2:ℝ)^n)^(2:ℝ)*
                              Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e) := by gcongr
                          _ = _ := by ring
                      calc
                        _ ≤ ∑n∈F,A*((2:ℝ)^n)^(2:ℝ) := Finset.sum_le_sum hbnd
                        _ = A*∑n∈F,((2:ℝ)^n)^(2:ℝ) := (Finset.mul_sum _ _ _).symm
                        _ ≤ _ := mul_le_mul_of_nonneg_left
                          (hsmall _ (Real.rpow_pos_of_pos hZ0 _) F hF) hA
                        _ = _ := by
                          rw [←Real.rpow_mul hZ0.le]
                          calc
                            _ = C*D *(η.modulus.absNorm:ℝ)^δ*
                                (Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e)*Z^((1/100:ℝ)*2)) := by ring
                            _ = _ := by rw [show Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e)*Z^((1/100:ℝ)*2)= Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) by
                                rw [←Real.rpow_add hZ0]
                                congr 1
                                ring]
                  let N : ℝ := ‖((1/(2*Real.pi):ℝ):ℂ)^3‖
                  have hN : 0≤N := norm_nonneg _
                  refine ⟨(1+N)*C,by positivity,?_⟩
                  intro η Z hZ F hF R hR T hT hdis length hl0 hl W hWS hWB
                  have hmain' := hmain η Z hZ F hF R hR T hT hdis length hl0 hl W hWS hWB
                  have hZ0 : 0<Z := lt_of_lt_of_le zero_lt_one hZ
                  let g : ℕ→ℝ := fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1
                    (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z (HeckeZeroSupremum.beta+8*e) (1/2) (17/50)
                  have hbnd (n : ℕ) (hn : n∈F) :
                      ‖finitePhysicalRows S hmax η (R n) T W (fun i=>Z^ length i) W0 W1
                        (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤N*g n := norm_finitePhysicalRows_le_absolute
                    e (HeckeZeroSupremum.beta+8*e) (1/2) (17/50) he he' (by linarith) le_rfl
                    (by linarith [HeckeZeroSupremum.beta_le_one]) le_rfl (by norm_num) le_rfl
                    S hS hmax hfirst η (R n) (fun u hu=>(hR n hn u hu).1) T hT hdis W _ W0 W1
                    a0 b0 a1 b1 ha0 ha1 hW0 hW1 _ _ Z (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
                  calc
                    _ ≤ _ := Finset.sum_le_sum hbnd
                    _ = _ := (Finset.mul_sum _ _ _).symm
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_left hmain' hN
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_right (by linarith : N≤1+N) (by positivity)
                    _ = _ := by ring
              refine ⟨C,hC,?_⟩
              intro η Z hZ T hT hdis length hl0 hl W hWS hWB
              let L := Z^(1/100:ℝ)
              have hrows (n : ℕ) (hn : n∈smallDyadicIndices L) (u : FreeRow) (hu : u∈smallDyadicRows L n) :
                  u.val≠1 ∧ (2:ℝ)^n≤ (Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm ∧
                    (Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm ≤2*(2:ℝ)^n := by
                have hh := mem_dyadicRows.mp (mem_smallDyadicRows.mp hu).1
                exact ⟨hh.1,by simpa only [one_mul,rowNorm] using hh.2.1,by simpa only [one_mul,rowNorm] using hh.2.2.le⟩
              have heq := sum_small_dyadicRows L (physicalRowValue S hmax η T W (fun i=>Z^ length i) W0 W1
                (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z)
              change finitePhysicalRows S hmax η (rowBand 1 L) T W (fun i=>Z^ length i) W0 W1
                (Z^(17/48)) (Z^(23/48)) Z=
                ∑n∈smallDyadicIndices L,finitePhysicalRows S hmax η (smallDyadicRows L n) T W (fun i=>Z^ length i) W0 W1
                  (Z^(17/48)) (Z^(23/48:ℝ)) Z at heq
              rw [heq]
              exact (norm_sum_le _ _).trans (hmain η Z hZ _ (fun n hn=>mem_smallDyadicIndices.mp hn)
                    (smallDyadicRows L) hrows T hT hdis length hl0 hl W hWS hWB)
          obtain ⟨Cl,hCl,hl⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → Summable (fun n=>finitePhysicalRows S hmax η (dyadicRows (Z^((13/16:ℝ)+ζ)) n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z) ∧ ∑'n,‖finitePhysicalRows S hmax η (dyadicRows (Z^((13/16:ℝ)+ζ)) n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖ ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) by
              obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀R : ℕ→Finset FreeRow, (∀n u,u∈R n → u.val≠1 ∧ Z^((13/16:ℝ)+ζ)*(2:ℝ)^n≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)) → ∀(T : Fin K→Finset PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → Summable (fun n=>finitePhysicalRows S hmax η (R n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z) ∧ ∑'n,‖finitePhysicalRows S hmax η (R n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖ ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) by
                  obtain ⟨r,C,hr,hC,hmain⟩ := show ∃r C : ℝ,(17/50:ℝ)≤r ∧ 0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀R : ℕ→Finset FreeRow, (∀n u,u∈R n → u.val≠1 ∧ Z^((13/16:ℝ)+ζ)*(2:ℝ)^n≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)) → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → Summable (fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r) ∧ ∑'n,absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(-saving) by
                      obtain ⟨r,hr,hr',hpower⟩ := show ∃r : ℝ,(17/50:ℝ)≤r ∧ 8/5+δ<r ∧ (53/32:ℝ)+((13/16:ℝ)+ζ)*(8/5+δ)-ζ*r≤-saving by
                          obtain ⟨r,hr⟩ := exists_gt (max (17/50) (max (8/5+δ)
                            ((53/32 +(13/16 +ζ)*(8/5+δ)+saving)/ζ)))
                          refine ⟨r,((le_max_left (17/50) _).trans_lt hr).le,(le_trans (le_max_left (8/5+δ) _) (le_max_right (17/50) _)).trans_lt hr,?_⟩
                          nlinarith [(div_lt_iff₀ hζ).mp ((le_trans (le_max_right (8/5+δ) _) (le_max_right (17/50) _)).trans_lt hr)]
                      obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀R : ℕ→Finset FreeRow, (∀n u,u∈R n → u.val≠1 ∧ Z^((13/16:ℝ)+ζ)*(2:ℝ)^n≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)) → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → Summable (fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r) ∧ ∑'n,absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r ≤C*(η.modulus.absNorm:ℝ)^δ*Z^((53/32:ℝ)+((13/16:ℝ)+ζ)*(8/5+δ)-ζ*r) by
                          obtain ⟨C,hC,hmain⟩ := show ∃C : ℝ,0<C ∧ ∀(η : Character) (Z U : ℝ),1≤Z → 1≤U → ∀R : Finset FreeRow, (∀u∈R,u.val≠1 ∧ U≤((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ) ∧ ((Ideal.span {u.val}:Ideal OAI.SevenEighths.HeckeFamily.O).absNorm:ℝ)≤2*U) → ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S), (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) → ∀length : Fin K→ℝ,(∀i,0≤length i) → ∑i,length i =(1/6:ℝ) → ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) → absolutePhysicalDyadIntegral S hS hmax η R T hT W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r ≤C*(η.modulus.absNorm:ℝ)^δ*Z^((53/32:ℝ)+(13/16:ℝ)*r)*U^(8/5+δ-r) by
                              obtain ⟨C,hC,hmain⟩ := calibrated_physical_dyad_integral K (1/2000) δ a b r B
                                2 2 (by norm_num) (by norm_num) hδ (by linarith) ha hb hr hB
                                (by norm_num) (by linarith [HeckeZeroSupremum.beta_le_one]) (by norm_num)
                                S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
                              refine ⟨C,hC,?_⟩
                              intro η Z U hZ hU R hR T hT hdis length hl0 hl W hWS hWB
                              have hZ0 : 0<Z := lt_of_lt_of_le zero_lt_one hZ
                              have hYp (i : Fin K) : 1≤Z^ length i := Real.one_le_rpow hZ (hl0 i)
                              apply ((hmain η U hU R hR T hT hdis _ hYp W hWS hWB
                                    (Z^(17/48)) (Z^(23/48)) Z (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0).2).trans_eq
                              calc
                                _ = C*η.modulus.absNorm^δ *U^(8/5+δ-r)*
                                  ((∏i,(Z^ length i)^r)*((Z^(17/48:ℝ))^(1/2-r)*Z^(2+r-1)*(Z^(23/48:ℝ))^((2:ℝ)-1))) := by ring
                                _ = _ := by rw [large_source_scale Z hZ0 length hl r];ring
                          refine ⟨C*(1-2^(8/5+δ-r))⁻¹,mul_pos hC (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))),?_⟩
                          intro η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
                          have hZ0 := lt_of_lt_of_le zero_lt_one hZ
                          let f : ℕ→ℝ := fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1
                            (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r
                          let g : ℕ→ℝ := fun n=>Z^((53/32:ℝ)+(13/16:ℝ)*r)*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)^(8/5+δ-r)
                          let A : ℝ := C*(η.modulus.absNorm:ℝ)^δ
                          have hf0 (n : ℕ) : 0≤f n := by
                              apply MeasureTheory.integral_nonneg
                              intro p
                              exact mul_nonneg (norm_nonneg _) (physicalDyadNorm_nonneg S hS hmax η (R n) T hT W (fun i => Z ^ length i) _ _ _)
                          have hbnd (n : ℕ) : f n≤A*g n := by
                            have hUn : 1≤Z^((13/16:ℝ)+ζ)*(2:ℝ)^n :=
                              one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hZ (by linarith)) (one_le_pow₀ (by norm_num))
                            have hh := hmain η Z (Z^((13/16:ℝ)+ζ)*(2:ℝ)^n) hZ hUn (R n) (hR n) T hT hdis length hl0 hl W hWS hWB
                            grind
                          have hg : Summable g := show Summable (fun n : ℕ=>Z^((53/32:ℝ)+(13/16:ℝ)*r)*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)^(8/5+δ-r)) by
                              simp_rw [large_geometric_scale Z ζ δ r hZ0]
                              exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
                                (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
                          have hf : Summable f := Summable.of_nonneg_of_le hf0 hbnd (hg.mul_left A)
                          refine ⟨hf,?_⟩
                          calc
                            ∑'n,f n ≤ ∑'n,A*g n := hf.tsum_le_tsum hbnd (hg.mul_left A)
                            _ = A* ∑'n,g n := tsum_mul_left
                            _ = A*(Z^((53/32:ℝ)+((13/16:ℝ)+ζ)*(8/5+δ)-ζ*r)*(1-(2:ℝ)^(8/5+δ-r))⁻¹) := by
                              rw [show ∑'n,g n =_ from (show ∑'n : ℕ,Z^((53/32:ℝ)+(13/16:ℝ)*r)*(Z^((13/16:ℝ)+ζ)*(2:ℝ)^n)^(8/5+δ-r) = Z^((53/32:ℝ)+((13/16:ℝ)+ζ)*(8/5+δ)-ζ*r)*(1-(2:ℝ)^(8/5+δ-r))⁻¹ by
                                  simp_rw [large_geometric_scale Z ζ δ r hZ0]
                                  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
                                    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))])]
                            _ = _ := by ring
                      refine ⟨r,C,hr,hC,?_⟩
                      intro η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
                      obtain ⟨hs,hb⟩ := hmain η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
                      refine ⟨hs,hb.trans ?_⟩
                      gcongr
                  let N : ℝ := ‖((1/(2*Real.pi):ℝ):ℂ)^3‖
                  have hN : 0≤N := norm_nonneg _
                  refine ⟨(1+N)*C,by positivity,?_⟩
                  intro η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
                  obtain ⟨hgs,hgb⟩ := hmain η Z hZ R hR T hT hdis length hl0 hl W hWS hWB
                  have hZ0 : 0<Z := lt_of_lt_of_le zero_lt_one hZ
                  let f : ℕ→ℂ := fun n=>finitePhysicalRows S hmax η (R n) T W (fun i=>Z^ length i) W0 W1
                    (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z
                  let g : ℕ→ℝ := fun n=>absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^ length i) W0 W1
                    (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z 2 2 r
                  have hbnd (n : ℕ) : ‖f n‖≤N*g n := norm_finitePhysicalRows_le_absolute
                    (1/2000) 2 2 r (by norm_num) (by norm_num) (by norm_num)
                    (by linarith [HeckeZeroSupremum.beta_le_one]) (by norm_num) (by norm_num) (by norm_num) hr
                    S hS hmax hfirst η (R n) (fun u hu=>(hR n u hu).1) T hT hdis W _ W0 W1
                    a0 b0 a1 b1 ha0 ha1 hW0 hW1 _ _ Z (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
                  have hns := Summable.of_nonneg_of_le (fun n=>norm_nonneg _) hbnd (hgs.mul_left N)
                  refine ⟨hns.of_norm,?_⟩
                  calc
                    _ ≤ _ := hns.tsum_le_tsum hbnd (hgs.mul_left N)
                    _ = _ := tsum_mul_left
                    _ ≤ _ := mul_le_mul_of_nonneg_left hgb hN
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_right (by linarith : N≤1+N) (by positivity)
                    _ = _ := by ring
              refine ⟨C,hC,?_⟩
              intro η Z hZ T hT hdis length hl0 hl W hWS hWB
              apply hmain η Z hZ _ _ T hT hdis length hl0 hl W hWS hWB
              intro n u hu
              have hh := mem_dyadicRows.mp hu
              exact ⟨hh.1,hh.2.1,hh.2.2.le⟩
          refine ⟨Cs+Cl,add_pos hCs hCl,?_⟩
          intro η Z hZ T hT hdis length hl0 hlength W hWS hWB
          have hZ0 := lt_of_lt_of_le zero_lt_one hZ
          have hdec := canonical_physical_probe_partition S hS hmax η T
            (fun i P hP=>outside_prime_supported S hS.bad P (hT i P hP)) W (fun i=>Z^ length i) W0 W1
            a0 b0 a1 b1 ha0 ha1 hW0 hW1 (Z^(17/48)) (Z^(23/48)) Z
            (Z^(1/100)) (Z^(13/16 +ζ)) (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
            (Real.one_le_rpow hZ (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hZ (by linarith))
          have hl' := hl η Z hZ T hT hdis length hl0 hlength W hWS hWB
          rw [show ∑n∈smallDyadicIndices (Z^(1/100:ℝ)),finitePhysicalRows S hmax η (smallDyadicRows (Z^(1/100:ℝ)) n) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z = finitePhysicalRows S hmax η (rowBand 1 (Z^(1/100:ℝ))) T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z from (sum_small_dyadicRows (Z^(1/100:ℝ)) (physicalRowValue S hmax η T W (fun i=>Z^ length i) W0 W1
                (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z)).symm] at hdec
          rw [hdec, ←show principalPhysicalPool η S T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z= ∑P : ∀i,T i,(∏i,W i _)* principalRowIntegral η S (fun i=>OAI.CompletedGauss.primaryGenerator (P i).val.val) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z from rfl,add_sub_cancel_left, show ∀a b c : ℂ,a+b+c-b=a+c from fun a b c=>by ring]
          apply (norm_add_le _ _).trans
          apply (add_le_add (hs η Z hZ T hT hdis length hl0 hlength W hWS hWB) ((norm_tsum_le_tsum_norm hl'.1.norm).trans hl'.2)).trans
          calc
            _ ≤ (Cs+Cl)*η.modulus.absNorm^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+
                (Cs+Cl)*η.modulus.absNorm^δ*Z^(-saving) := by gcongr <;> linarith
            _ = _ := by ring
      obtain ⟨C1,hC1,h1⟩ := finite_cube_arbitrary_saving (ι:=ι) K τ saving b ζ B hτ hb hζ' hB e he he'
        S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
      refine ⟨C0+C1,add_pos_of_pos_of_nonneg hC0 hC1,?_⟩
      intro η Z hZ T hT hdis length hl0 hl hpool W hWS hWB alpha base H idx ψ hbin
      let R := rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))
      have hR (u : FreeRow) (hu : u∈R) : u.val≠1 ∧ (Ideal.span {u.val}:Ideal O).absNorm ≤Z^((13/16:ℝ)+ζ) :=
        ⟨(mem_rowBand.mp hu).1,(mem_rowBand.mp hu).2.2.le⟩
      have h1' := h1 η Z hZ R hR T hT hdis length hl hpool W hWB alpha base H idx ψ hbin
      let E := Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e)+Z^(-saving)
      apply (norm_sub_le_norm_sub_add_norm_sub _
        (finitePhysicalRows S hmax η R T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z) _).trans
      exact (add_le_add (show ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1 (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^ length i) (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- principalPhysicalPool η S T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z- finitePhysicalRows S hmax η R T W (fun i=>Z^ length i) W0 W1 (Z^(17/48:ℝ)) (Z^(23/48:ℝ)) Z‖≤ C0*(η.modulus.absNorm:ℝ)^2*E from (h0 η Z hZ T hT hdis length hl0 hl W hWS hWB).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
              rw [←Real.rpow_two]
              exact Real.rpow_le_rpow_of_exponent_le (HeckeLogarithmicInput.modulus_norm_ge_one η) (by linarith)) hC0.le) (show 0≤E by
              positivity))) (h1'.trans (mul_le_mul_of_nonneg_left (show Z^(-saving)≤E by
                      have : 0≤Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) := Real.rpow_nonneg (by linarith) _
                      linarith) (mul_nonneg hC1 (sq_nonneg (η.modulus.absNorm:ℝ)))))).trans_eq (by ring)
  obtain ⟨n,hn,hwidth⟩ := show ∃n : ℕ,0<n ∧ (49/100:ℝ)≤n*e by
      refine ⟨⌈ 49/100 /e⌉₊+1,by omega,?_⟩
      push_cast
      nlinarith [(div_le_iff₀ he).mp (Nat.le_ceil (49/100 /e))]
  refine ⟨C,hC,n,hn,?_⟩
  intro η Z hZ hZT T hT hdis length hl0 hl hpool W hWS hWB ψ
  obtain ⟨idx,grid,hbins⟩ := exists_source_cube_bins e (Z^τ) he hZT n hn hwidth S hS.prime η ψ
  refine ⟨idx,grid,?_,?_,?_⟩
  · intro u
    exact ⟨(hbins u).1,(hbins u).2.1,(hbins u).2.2.1,(hbins u).2.2.2.2.2.2.1⟩
  · intro u
    rcases hbins u with ⟨hi,hin,hgrid,ha0,ha1,hBH,hbuffer,hlo,hhi,hnext,hzero⟩
    exact ⟨ha0,ha1,hlo,hhi,hnext,hzero⟩
  · apply hbound η Z hZ T hT hdis length hl0 hl hpool W hWS hWB
      _ _ _ idx ψ
    intro u hu
    rcases hbins u with ⟨hi,hin,hgrid,ha0,ha1,hBH,hbuffer,hlo,hhi,hnext,hzero⟩
    refine ⟨ha0,ha1,hZT,hBH,?_,hnext⟩
    linarith
