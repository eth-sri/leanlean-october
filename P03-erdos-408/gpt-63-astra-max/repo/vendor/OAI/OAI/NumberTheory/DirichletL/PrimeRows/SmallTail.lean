module

public import OAI.NumberTheory.DirichletL.PrimeRows.SmallDyad

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section

lemma small_dyadic_square_sum : ∃C : ℝ,0<C ∧ ∀H : ℝ,0<H → ∀F : Finset ℕ,
    (∀n∈F,(2:ℝ)^n≤H) → (∑n∈F,((2:ℝ)^n) ^ᵣ 2)≤C*H ^ᵣ 2 := by
  obtain ⟨C,hC,hmain⟩ := CompletedDyadic.kernel_sum_bound 2 3 (by norm_num) <| by norm_num
  refine ⟨8*C,by positivity,?_⟩
  intro H hH F hF
  obtain ⟨hs,hb⟩ := hmain H⁻¹ <| inv_pos.mpr hH
  have hpoint (n : ℕ) (hn : n∈F) : ((2:ℝ)^n) ^ᵣ 2≤8*CompletedDyadic.kernelTerm H⁻¹ 2 3 n := by
    have hd : 0<1+H⁻¹*(2:ℝ)^n := by positivity
    have hu : H⁻¹*(2:ℝ)^n≤1 := by
      rw [mul_comm,←div_eq_mul_inv]
      exact div_le_one hH |>.mpr <| hF n hn
    have hh : (1+H⁻¹*(2:ℝ)^n)^3≤(2:ℝ)^3 := pow_le_pow_left₀ hd.le (by linarith) 3
    unfold CompletedDyadic.kernelTerm
    norm_num only [Real.rpow_natCast,Real.rpow_ofNat]
    rw [←mul_div_assoc]
    apply le_div_iff₀ (pow_pos hd 3) |>.mpr
    have hm := mul_le_mul_of_nonneg_left hh <| sq_nonneg <| (2:ℝ)^n
    norm_num at hm
    nlinarith only [hm]
  exact le_trans
    (le_of_le_of_eq (Finset.sum_le_sum hpoint) (Finset.mul_sum _ _ _).symm)
    <| le_trans
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum F fun n _=>by unfold CompletedDyadic.kernelTerm;positivity) <| by norm_num)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hb <| by norm_num) <| by simp <;> ring

end
open scoped Classical
open Set HeckeFamily HeckeInverseAmplification ProbePhysical

theorem small_physical_dyads_sum (K : ℕ) (e δ a b B : ℝ)
    (he : 0<e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1/2)
    (ha : 0<a) (hb : 0<b) (hB : 0≤B) (hβ : (7/8:ℝ)≤HeckeZeroSupremum.beta)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (Z : ℝ),1≤Z → ∀F : Finset ℕ,
      (∀n∈F,(2:ℝ)^n≤Z ^ᵣ (1/100)) → ∀R : ℕ→Finset FreeRow,
      (∀n∈F,∀u∈R n,u.val≠1 ∧ (2:ℝ)^n≤𝒩 (⟮u.val⟯:HeckeIdeal) ∧
        𝒩 (⟮u.val⟯:HeckeIdeal)≤2*(2:ℝ)^n) →
      ∀(T : Fin K→Finset PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective fun i=>P i |>.val) →
      ∀length : Fin K→ℝ,(∀i,0≤length i) → (∑i,length i)=(1/6:ℝ) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤B) →
      (∑n∈F,absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z (HeckeZeroSupremum.beta+8*e) (1/2) (17/50))
      ≤C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) := by
  obtain ⟨C,hC,hmain⟩ := calibrated_physical_dyad_integral K e δ a b (17/50) B
    (HeckeZeroSupremum.beta+8*e) (1/2) he he' hδ (by linarith) ha hb le_rfl hB
    (by linarith) le_rfl le_rfl S hS hmax hfirst W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  obtain ⟨D,hD,hsmall⟩ := small_dyadic_square_sum
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro η Z hZ F hF R hR T hT hdis length hl0 hl W hWS hWB
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  have hYp (i : Fin K) : 1≤Z^length i := Real.one_le_rpow hZ <| hl0 i
  let A := C*(η.modulus.absNorm:ℝ)^δ*Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e)
  have hA : 0≤A := by dsimp [A];positivity
  have hbnd (n : ℕ) (hn : n∈F) :
      absolutePhysicalDyadIntegral S hS hmax η (R n) T hT W (fun i=>Z^length i) W0 W1
        (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z (HeckeZeroSupremum.beta+8*e) (1/2) (17/50)
      ≤A*((2:ℝ)^n) ^ᵣ 2 := by
    have hUn : 1≤(2:ℝ)^n := one_le_pow₀ <| by norm_num
    have hh := hmain η ((2:ℝ)^n) hUn (R n) (hR n hn) T hT hdis (fun i=>Z^length i) hYp
      W hWS hWB (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z
      (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0 |>.2
    have hpow : ((2:ℝ)^n)^(8/5+δ-(17/50:ℝ))≤((2:ℝ)^n) ^ᵣ 2 :=
      Real.rpow_le_rpow_of_exponent_le hUn <| by linarith
    calc
      _ ≤ C*(η.modulus.absNorm:ℝ)^δ*((2:ℝ)^n)^(8/5+δ-(17/50:ℝ))*
          Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e) := by
        apply hh.trans_eq
        rw [←small_source_scale Z hZ0 length hl HeckeZeroSupremum.beta e]
        ring
      _ ≤ C*(η.modulus.absNorm:ℝ)^δ*((2:ℝ)^n) ^ᵣ 2*
          Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ A*∑n∈F,((2:ℝ)^n) ^ᵣ 2 :=
      le_of_le_of_eq (Finset.sum_le_sum hbnd) (Finset.mul_sum _ _ _).symm
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (hsmall (Z ^ᵣ (1/100)) (Real.rpow_pos_of_pos hZ0 _) F hF) hA) <| by
      dsimp [A]
      rw [←Real.rpow_mul hZ0.le]
      have he : Z^(HeckeZeroSupremum.beta-11/16-79/800+8*e)*Z^((1/100:ℝ)*2)=
          Z^(HeckeZeroSupremum.beta-11/16-63/800+8*e) := by
        rw [←Real.rpow_add hZ0]
        congr 1
        ring
      grind

end OAI.SevenEighths.ProbeHighRowFamily
