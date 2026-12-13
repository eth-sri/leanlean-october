module

public import OAI.NumberTheory.DirichletL.Moments.HeckeHeight
public import OAI.NumberTheory.DirichletL.Moments.Extraction
public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentHeckeSlots
open scoped Classical ContDiff
open HeckeFamily CenteredMomentHeckeHeight CenteredMomentCounting CenteredMomentTwist

section
variable (η : Character) (m A z : Eis)

def rowSlot (S : EisIdeals)
    (β : EisIdeal → ℂ) (t : ℝ) : ℂ :=
  ∑ P ∈ S, β P * (idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P) *
    (Ideal.absNorm P:ℂ)^(Complex.I*t)

theorem row_twisted_coefficient_norm (t : ℝ)
    (P : EisIdeal) (hP : P ≠ 0) :
    ‖idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P *
      (Ideal.absNorm P:ℂ)^(Complex.I*t)‖ ≤ 1 := by
  rw [norm_mul, norm_mul, show (Ideal.absNorm P:ℂ)=(𝒩 P:ℂ) by simp,
    norm_real_imaginary_power _ t <| by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hP, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η P) |>.trans
    <| CanonicalRowCompletion.idealRowHom_norm _ _

theorem rowSlot_bound (S : EisIdeals)
    (β : EisIdeal → ℂ) (t H M : ℝ) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hβ : ∀ P ∈ S, ‖β P‖ ≤ M)
    (hN : ∀ P ∈ S, β P ≠ 0 → 𝒩 P ≤ H) :
    ‖rowSlot η m A z S β t‖ ≤ 128*M*H := by
  let f := fun P => if P ∈ S then
    β P * (idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P) *
      (Ideal.absNorm P:ℂ)^(Complex.I*t) else 0
  have hf0 : f 0=0 := by simp only [f, map_zero, zero_mul, mul_zero, ite_self]
  have hf : ∀ P, ‖f P‖ ≤ M := by
    intro P
    by_cases hP : P ∈ S
    · by_cases hP0 : P=0
      · rw [hP0,hf0,norm_zero]; exact hM
      · dsimp only [f]; rw [ite_eq_left hP, mul_assoc, norm_mul]
        exact mul_le_mul (hβ P hP) (row_twisted_coefficient_norm η m A z t P hP0)
          (norm_nonneg _) hM |>.trans_eq <| mul_one M
    · simp only [f,ite_eq_right hP,norm_zero]; exact hM
  have hsup : ∀ P, f P ≠ 0 → 𝒩 P ≤ H := by
    intro P hP
    have hm : P ∈ S := by by_contra hn; exact hP <| by simp only [f,ite_eq_right hn]
    exact hN P hm fun hz => hP <| by simp only [f,ite_eq_left hm,hz,zero_mul]
  have he : (∑' P, f P)=rowSlot η m A z S β t := by
    rw [tsum_eq_sum (s := S) fun P hP => by simp only [f,ite_eq_right hP]]
    unfold rowSlot
    exact Finset.sum_congr rfl fun P hP => by simp only [f,ite_eq_left hP]
  rw [← he]
  apply norm_tsum_ideal_ball <;> assumption

end
variable {ι : Type*} [Fintype ι]

theorem whole_product_normalization (R : ℂ) (q : ι → ℂ) (k p : ι → ℝ)
    (D T L : ℝ) (hD : 0 ≤ D) (hT : 0 < T) (hL : 0 < L)
    (_hk : ∀ i, 0 ≤ k i) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, ‖q i‖ ≤ k i*p i)
    (hR : ‖(Real.sqrt T:ℂ)⁻¹*R‖ ≤ D*(Real.sqrt T/L)) :
    ‖(Real.sqrt <| T*∏ i,p i:ℂ)⁻¹*(R*∏ i,q i)‖ ≤
      D*(∏ i,k i)*(Real.sqrt (T*∏ i,p i)/L) := by
  have hP : 0 < ∏ i,p i := Finset.prod_pos fun i _ => hp i
  have hTP := mul_pos hT hP
  have hsT := Real.sqrt_pos.2 hT
  have hsTP := Real.sqrt_pos.2 hTP
  have hQ : ‖∏ i,q i‖ ≤ (∏ i,k i)*(∏ i,p i) := by
    rw [norm_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hq i
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hsT.le] at hR
  have hR' : ‖R‖ ≤ D*T/L := by
    have h := mul_le_mul_of_nonneg_left hR hsT.le
    rw [← mul_assoc,mul_inv_cancel₀ hsT.ne',one_mul] at h
    have hs := Real.sq_sqrt hT.le
    convert h using 1
    trans D*Real.sqrt T^2/L
    · rw [hs]
    · ring
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hsTP.le,norm_mul]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul hR' hQ (norm_nonneg _) <| by positivity) <| inv_nonneg.mpr hsTP.le) <| by
      grind

def centeredSlotRow (η : Character) (m A z : Eis) (W₁ W₂ : ℝ → ℂ)
    (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
    (p : ι → ℝ) (t X₁ X₂ Y₁ Y₂ T : ℝ) : ℂ :=
  (Real.sqrt <| T*∏ i,p i:ℂ)⁻¹ *
    ((rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂-
      rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂)*
      ∏ i,rowSlot η m A z (S i) (β i) t)

end OAI.SevenEighths.CenteredMomentHeckeSlots

namespace OAI.SevenEighths.CenteredMomentHeckeExpansion
open scoped Classical ContDiff
open HeckeFamily CenteredMomentHeckeHeight CenteredMomentHeckeSlots CenteredMomentRectangle
open CenteredMomentMask

section
variable (η : Character) (m A z : Eis)

def rowWeight (t : ℝ) : EisIdeal →*₀ ℂ where
  toFun I := idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*(A*z)) I*
    (Ideal.absNorm I:ℂ)^(Complex.I*t)
  map_one' := by simp only [map_one,Nat.cast_one,Complex.one_cpow,one_mul]
  map_zero' := by simp only [map_zero,zero_mul,mul_zero]
  map_mul' I J := by
    have hpow : ((Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ))^(Complex.I*t) =
        (Ideal.absNorm I:ℂ)^(Complex.I*t)*(Ideal.absNorm J:ℂ)^(Complex.I*t) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg <| Ideal.absNorm I : (0:ℝ) ≤ Ideal.absNorm I)
        (Nat.cast_nonneg <| Ideal.absNorm J : (0:ℝ) ≤ Ideal.absNorm J) <| Complex.I*t
    simp only [map_mul,Nat.cast_mul,hpow]
    ring

theorem rowTwistedSum_eq_weight (t : ℝ) (W : ℝ → ℂ) (X : ℝ) :
    rowTwistedSum η m A z W t X =
      ∑' I : EisIdeal, rowWeight η m A z t I*W (𝒩 I/X) := rfl

theorem rowSlot_eq_weight (S : EisIdeals)
    (β : EisIdeal → ℂ) (t : ℝ) :
    rowSlot η m A z S β t = ∑ P ∈ S, β P*rowWeight η m A z t P := by
  unfold rowSlot
  apply Finset.sum_congr rfl
  intro P hP
  simp only [rowWeight,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
  ring

theorem actual_hecke_rectangle_sum (t : ℝ)
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b₁)
    (hs₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    (∑' I : EisIdeal, ∑' J : EisIdeal,
      rowWeight η m A z t (I * J) * idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      rowTwistedSum η m A z W₁ t X₁ * rowTwistedSum η m A z W₂ t X₂ -
        rowTwistedSum η m A z W₁ t Y₁ * rowTwistedSum η m A z W₂ t Y₂ := by
  let w := rowWeight η m A z t
  let f₁ := fun I : EisIdeal => w I * W₁ (𝒩 I / X₁)
  let f₂ := fun J : EisIdeal => w J * W₂ (𝒩 J / X₂)
  let g₁ := fun I : EisIdeal => w I * W₁ (𝒩 I / Y₁)
  let g₂ := fun J : EisIdeal => w J * W₂ (𝒩 J / Y₂)
  have hf₁ := annular_ideal_sum_summable w W₁ b₁ X₁ hX₁ hs₁
  have hf₂ := annular_ideal_sum_summable w W₂ b₂ X₂ hX₂ hs₂
  have hg₁ := annular_ideal_sum_summable w W₁ b₁ Y₁ hY₁ hs₁
  have hg₂ := annular_ideal_sum_summable w W₂ b₂ Y₂ hY₂ hs₂
  have hterm (I J : EisIdeal) :
      rowWeight η m A z t (I * J) * idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
        f₁ I * f₂ J - g₁ I * g₂ J := by
    rw [map_mul]
    dsimp only [idealRectangle, f₁, f₂, g₁, g₂, w]
    ring
  simp_rw [hterm]
  have hinner (I : EisIdeal) : (∑' J : EisIdeal, (f₁ I * f₂ J - g₁ I * g₂ J)) =
      f₁ I * (∑' J : EisIdeal, f₂ J) - g₁ I * (∑' J : EisIdeal, g₂ J) := by
    rw [Summable.tsum_sub (hf₂.mul_left _) <| hg₂.mul_left _, tsum_mul_left, tsum_mul_left]
  simp_rw [hinner]
  rw [Summable.tsum_sub (hf₁.mul_right _) <| hg₁.mul_right _, tsum_mul_right, tsum_mul_right]
  rfl

end
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A z : Eis) (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ) (t : ℝ)

theorem live_slot_product :
    (∏ i,rowSlot η m A z (S i) (β i) t) =
      ∑ v : (i : ι) → S i, (∏ i,β i (v i))*rowWeight η m A z t (∏ i,(v i:EisIdeal)) := by
  have hs (i : ι) : rowSlot η m A z (S i) (β i) t =
      ∑ P : S i, β i P*rowWeight η m A z t P := by
    rw [rowSlot_eq_weight]
    exact Finset.sum_coe_sort (S i) (fun P => β i P*rowWeight η m A z t P) |>.symm
  simp_rw [hs]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_prod,← Finset.prod_mul_distrib]

variable (W₁ W₂ : ℝ → ℂ)

theorem actual_slot_rectangle_sum (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b₁)
    (hs₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    (∑ v : (i : ι) → S i, (∏ i,β i (v i))*
      ∑' I : EisIdeal, ∑' J : EisIdeal,
        rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂-
       rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂)*
       ∏ i,rowSlot η m A z (S i) (β i) t := by
  have ht (v : (i : ι) → S i) (I J : EisIdeal) :
      rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
        rowWeight η m A z t (∏ i,(v i:EisIdeal))*
          (rowWeight η m A z t (I*J)*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) := by
    simp only [map_mul]; ring
  simp_rw [ht,tsum_mul_left]
  rw [actual_hecke_rectangle_sum η m A z t W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂,
    live_slot_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem common_extracted_slot_rectangle (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    (∑ v : (i : ι) → S i, (∏ i,β i (v i))*
      ∑' I : EisIdeal, ∑' J : EisIdeal,
        rowWeight η m A z t ((∏ i,(v i:EisIdeal))*(B₁*I)*(B₂*J))*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)) =
      rowWeight η m A z t (B₁*B₂)*
        ∑ v : (i : ι) → S i, (∏ i,β i (v i))*
          ∑' I : EisIdeal, ∑' J : EisIdeal,
            rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
              idealRectangle W₁ W₂ (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
                (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) I J := by
  have ht (v : (i : ι) → S i) (I J : EisIdeal) :
      rowWeight η m A z t ((∏ i,(v i:EisIdeal))*(B₁*I)*(B₂*J))*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) =
      rowWeight η m A z t (B₁*B₂)*
        (rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
            (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) I J) := by
    rw [CenteredMomentExtraction.idealRectangle_extract]
    simp only [map_mul]
    ring
  simp_rw [ht,tsum_mul_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  ring

end OAI.SevenEighths.CenteredMomentHeckeExpansion

namespace OAI.SevenEighths.CenteredMomentDivisorAllocation
open scoped Classical
open IdealMobiusDivisorSum UniqueFactorizationMonoid
variable {ι : Type*} [DecidableEq ι]

def nonemptySelections (s : Finset ι) : Finset <| Finset ι := s.powerset.erase ∅

section
variable (P : EisIdeal) (hP : Prime P) (s : Finset ι) (v : ι → EisIdeal)
include hP

omit [DecidableEq ι] in
theorem prime_complement :
    (∏ i ∈ s, (1-(if P ∣ v i then (1:ℂ) else 0))) =
      if P ∣ ∏ i ∈ s,v i then 0 else 1 := by
  by_cases h : P ∣ ∏ i ∈ s,v i
  · rw [ite_eq_left h]
    obtain ⟨i,hi,hd⟩ := hP.dvd_finsetProd_iff v |>.mp h
    exact Finset.prod_eq_zero hi <| by simp only [ite_eq_left hd,sub_self]
  · rw [ite_eq_right h]
    apply Finset.prod_eq_one
    intro i hi
    simp only [ite_eq_right fun hh => h <| hP.dvd_finsetProd_iff v |>.mpr ⟨i,hi,hh⟩,sub_zero]

theorem prime_factor_allocation :
    (if P ∣ ∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ J ∈ nonemptySelections s, (-1:ℂ)^(J.card+1)*
        ∏ i ∈ J, if P ∣ v i then (1:ℂ) else 0 := by
  let f := fun J : Finset ι => (-1:ℂ)^J.card*∏ i ∈ J,if P∣v i then (1:ℂ) else 0
  have he : (∑ J ∈ nonemptySelections s,f J)+1 =
      if P ∣ ∏ i ∈ s,v i then (0:ℂ) else 1 := by
    have hr := Finset.sum_erase_add s.powerset f <| Finset.mem_powerset.mpr <| Finset.empty_subset s
    have hh := Finset.prod_sub (fun _i => (1:ℂ))
      (if P∣v · then (1:ℂ) else 0) s
    simp only [Finset.prod_const_one,mul_one] at hh
    rw [prime_complement P hP s v] at hh
    simpa only [nonemptySelections,f,Finset.card_empty,pow_zero,Finset.prod_empty,one_mul] using hr.trans hh.symm
  have hn : (∑ J ∈ nonemptySelections s, (-1:ℂ)^(J.card+1)*
      ∏ i ∈ J,if P∣v i then (1:ℂ) else 0) = -(∑ J ∈ nonemptySelections s,f J) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    dsimp only [f]
    rw [pow_succ]
    ring
  grind

end

theorem squarefree_dvd_iff (D I : EisIdeal) (hD : Squarefree D) :
    D∣I ↔ ∀ P ∈ primeSupport D,P∣I := by
  constructor
  · intro hd P hP
    exact dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP) |>.trans hd
  · intro h
    rw [← squarefree_support_product_self hD]
    apply Finset.prod_dvd_of_coprime ?_ h
    intro P hP Q hQ hne
    let := Ideal.isPrime_of_prime (support_prime hP) |>.isMaximal (support_prime hP).ne_zero
    let := Ideal.isPrime_of_prime (support_prime hQ) |>.isMaximal (support_prime hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal hne

variable (D : EisIdeal)

abbrev Allocation (s : Finset ι) :=
  (P : primeSupport D) → nonemptySelections s

section
variable (hD : Squarefree D) (s : Finset ι) (v : ι → EisIdeal)

def allocationTerm (a : Allocation D s) : ℂ :=
  ∏ P : primeSupport D, (-1:ℂ)^((a P).val.card+1)*
    ∏ i ∈ a P |>.val, if (P:EisIdeal)∣v i then (1:ℂ) else 0

include hD in
theorem squarefree_mask_allocation :
    (if D∣∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ a : Allocation D s, allocationTerm D s v a := by
  have hprod : (if D∣∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∏ P : primeSupport D, if (P:EisIdeal)∣∏ i ∈ s,v i then (1:ℂ) else 0 := by
    by_cases hd : D∣∏ i ∈ s,v i
    · rw [ite_eq_left hd]
      symm
      apply Finset.prod_eq_one
      intro P hP
      rw [ite_eq_left <| squarefree_dvd_iff _ _ hD |>.mp hd P P.property]
    · rw [ite_eq_right hd]
      obtain ⟨P,hP,hnd⟩ := not_forall.mp (fun h => hd <| squarefree_dvd_iff _ _ hD |>.mpr h)
        |> fun h => by simpa only [not_forall,not_imp] using h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨P,hP⟩ : primeSupport D)) <| by simp only [ite_eq_right hnd]
  rw [hprod]
  have hl (P : primeSupport D) :
      (if (P:EisIdeal)∣∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ J : nonemptySelections s, (-1:ℂ)^(J.val.card+1)*
        ∏ i ∈ J.val, if (P:EisIdeal)∣v i then (1:ℂ) else 0 := by
    rw [prime_factor_allocation P (support_prime P.property) s v]
    exact Finset.sum_coe_sort (nonemptySelections s) (fun J =>
      (-1:ℂ)^(J.card+1)*∏ i ∈ J,if (P:EisIdeal)∣v i then (1:ℂ) else 0) |>.symm
  simp_rw [hl]
  exact Fintype.prod_sum _

end

theorem allocation_card_bound (s : Finset ι) :
    Fintype.card (Allocation D s) ≤ (2^(primeSupport D).card)^s.card := by
  have hc : (nonemptySelections s).card ≤ 2^s.card := by
    simpa only [nonemptySelections,Finset.card_powerset] using
      (Finset.card_erase_le (s := s.powerset) (a := (∅:Finset ι)))
  simp only [Fintype.card_fun,Fintype.card_coe]
  exact le_of_le_of_eq (Nat.pow_le_pow_left hc _) <| by simp only [← pow_mul,Nat.mul_comm]

end OAI.SevenEighths.CenteredMomentDivisorAllocation

namespace OAI.SevenEighths.CenteredMomentDivisorExtraction
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentDivisorAllocation
variable {ι : Type*} [DecidableEq ι]

variable (D : EisIdeal) (s : Finset ι)

section
variable (a : Allocation D s) (i : ι)

def selectedPrimes :
    Finset <| primeSupport D := Finset.univ.filter fun P => i ∈ (a P).val

def selectedDivisor : EisIdeal :=
  ∏ P ∈ selectedPrimes D s a i, (P:EisIdeal)

end

theorem selected_divides_factor (v : ι → EisIdeal)
    (a : Allocation D s) (hn : allocationTerm D s v a ≠ 0)
    (P : primeSupport D) (i : ι) (hi : i ∈ (a P).val) : (P:EisIdeal)∣v i := by
  have hP := Finset.prod_ne_zero_iff.mp hn P <| Finset.mem_univ P
  have hfactor := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hP).2 i hi
  by_contra h
  exact hfactor <| by simp only [ite_eq_right h]

theorem selectedDivisor_ne_zero (a : Allocation D s) (i : ι) :
    selectedDivisor D s a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P _ => support_prime P.property |>.ne_zero

theorem selectedDivisor_dvd (v : ι → EisIdeal)
    (a : Allocation D s) (hn : allocationTerm D s v a ≠ 0) (i : ι) :
    selectedDivisor D s a i ∣ v i := by
  apply Finset.prod_dvd_of_coprime ?_ ?_
  · intro P hP Q hQ hne
    let := Ideal.isPrime_of_prime (support_prime P.property) |>.isMaximal
      (support_prime P.property).ne_zero
    let := Ideal.isPrime_of_prime (support_prime Q.property) |>.isMaximal
      (support_prime Q.property).ne_zero
    exact Ideal.isCoprime_of_isMaximal fun he => hne <| Subtype.ext he
  · intro P hP
    exact selected_divides_factor D s v a hn P i (Finset.mem_filter.mp hP).2

end OAI.SevenEighths.CenteredMomentDivisorExtraction

namespace OAI.SevenEighths.CenteredMomentDivisorEnergy
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentDivisorAllocation
variable {ι α ρ : Type*} [DecidableEq ι]

theorem allocation_card_small_power (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : EisIdeal), D ≠ 0 → ∀ s : Finset ι, s.card ≤ N →
      (Fintype.card <| Allocation D s:ℝ) ≤ C*𝒩 D^ε := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound
    (ε/N) <| div_pos hε <| by exact_mod_cast hN
  refine ⟨C^N,pow_pos hC _,?_⟩
  intro D hD s hs
  exact le_trans
    (le_trans (by exact_mod_cast allocation_card_bound D s) <| pow_le_pow_right₀ (one_le_pow₀ <| by norm_num) hs)
    <| le_of_le_of_eq
      (pow_le_pow_left₀ (by positivity) (hb D hD) N)
      <| by
      rw [mul_pow,← Real.rpow_mul_natCast <| Nat.cast_nonneg _]
      congr 2
      field_simp

end OAI.SevenEighths.CenteredMomentDivisorEnergy
