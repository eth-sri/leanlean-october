module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily
public import OAI.NumberTheory.DirichletL.Moments.CoreFloor

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalAllocationShell
open scoped Classical
open CenteredMomentActiveDivisorShell CenteredMomentDivisorAllocation CenteredMomentDivisorRaw
open CenteredMomentDivisorBoundary CenteredMomentSlotRatios CenteredMomentUniformDivisorShell

lemma exact_max_cancellation (r r₁ : ℝ) :
    -r₁-max (r-r₁) 0 = -max r r₁ := by
  grind

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
variable (s : Source ι) (v : Source κ) (D : EisIdeal) (hD : Squarefree D)
  (a : Allocation D (Finset.univ : Finset (ι⊕Fin 2)))
  (b : Allocation D (Finset.univ : Finset (κ⊕Fin 2))) (_ha : a∈s.active D) (hb : b∈v.active D)
  (Z r : ℝ)

def exceptionalWeight : ℝ :=
  Z^(-Real.logb Z (formalReductionFactor D a s.P)-
    Real.logb Z (formalReductionFactor D b v.P)-
    max (r-Real.logb Z (formalReductionFactor D a s.P)) 0)

include hD _ha hb in
theorem active_exceptional_weight (hZ : 1<Z) :
    exceptionalWeight s v D a b Z r ≤ Z^(v.allowance Z-r)/𝒩 D := by
  have hz := zero_lt_one.trans hZ
  have hn : (0:ℝ)<Ideal.absNorm D := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero
  have hv := v.active_boundary D hD b hb Z hZ
  have hm := exact_max_cancellation r <| Real.logb Z <| formalReductionFactor D a s.P
  have he : -Real.logb Z (formalReductionFactor D a s.P)-
      Real.logb Z (formalReductionFactor D b v.P)-
      max (r-Real.logb Z (formalReductionFactor D a s.P)) 0 ≤
      v.allowance Z-r-Real.logb Z 𝒩 D := by
    linarith [le_max_left r (Real.logb Z <| formalReductionFactor D a s.P)]
  unfold exceptionalWeight
  apply Real.rpow_le_rpow_of_exponent_le hZ.le he |>.trans_eq
  rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' hn]

end

theorem actual_exceptional_shell
    (N : ℕ) (hι : Fintype.card ι≤N) (hκ : Fintype.card κ≤N) (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(s : Source ι) (v : Source κ) (Ds : EisIdeals),
      (∀D∈Ds,Squarefree D) → ∀T Z r : ℝ,1≤T → 1<Z →
      (∀D∈Ds,T≤𝒩 D) → (∀D∈Ds,𝒩 D<2*T) →
      (∑D∈Ds,∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r) ≤
        C*(2*T)^(2*ε)*Z^(v.allowance Z-r) := by
  obtain ⟨C₁,hC₁,hcard₁⟩ := CenteredMomentDivisorEnergy.allocation_card_small_power
    (ι:=ι⊕Fin 2) (N+2) (by omega) ε hε
  obtain ⟨C₂,hC₂,hcard₂⟩ := CenteredMomentDivisorEnergy.allocation_card_small_power
    (ι:=κ⊕Fin 2) (N+2) (by omega) ε hε
  refine ⟨256*C₁*C₂,by positivity,?_⟩
  intro s v Ds hD T Z r hT hZ hlo hhi
  have ht := zero_lt_one.trans_le hT
  have hz := zero_lt_one.trans hZ
  have hc₁ (D : EisIdeal) (hd : D∈Ds) : (s.active D |>.card:ℝ)≤C₁*𝒩 D^ε := by
    apply (show (s.active D |>.card:ℝ)≤Fintype.card (Allocation D (Finset.univ:Finset (ι⊕Fin 2))) by
      exact_mod_cast Finset.card_le_univ _).trans
    apply hcard₁ D (hD D hd).ne_zero Finset.univ
    simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  have hc₂ (D : EisIdeal) (hd : D∈Ds) : (v.active D |>.card:ℝ)≤C₂*𝒩 D^ε := by
    apply (show (v.active D |>.card:ℝ)≤Fintype.card (Allocation D (Finset.univ:Finset (κ⊕Fin 2))) by
      exact_mod_cast Finset.card_le_univ _).trans
    apply hcard₂ D (hD D hd).ne_zero Finset.univ
    simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  have hp (D : EisIdeal) (hd : D∈Ds) :
      (∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r)≤
        C₁*C₂*(2*T)^(2*ε)*(Z^(v.allowance Z-r)/T) := by
    have hn : (0:ℝ)<Ideal.absNorm D := ht.trans_le <| hlo D hd
    have he : 𝒩 D^ε*𝒩 D^ε=𝒩 D^(2*ε) := by
      rw [←Real.rpow_add hn]; congr 1; ring
    calc
      _ ≤ (s.active D |>.card:ℝ)*(v.active D |>.card:ℝ)*(Z^(v.allowance Z-r)/𝒩 D) :=
        le_of_le_of_eq (Finset.sum_le_sum fun a ha=>Finset.sum_le_sum fun b hb=>
          active_exceptional_weight s v D (hD D hd) a b ha hb Z r hZ) <| by simp; ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hc₁ D hd) (hc₂ D hd) (by positivity) <| by positivity) <| by positivity
      _ ≤ _ :=
        le_of_eq_of_le (by rw [←he]; ring) <| mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le (hhi D hd).le <| by positivity) <| by positivity)
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hz.le _) ht <| hlo D hd) (by positivity) <| by positivity
  calc
    _ ≤ (Ds.card:ℝ)*(C₁*C₂*(2*T)^(2*ε)*(Z^(v.allowance Z-r)/T)) :=
      le_of_le_of_eq (Finset.sum_le_sum hp) <| by simp
    _ ≤ 256*C₁*C₂*(2*T)^(2*ε)*Z^(v.allowance Z-r) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right (divisor_dyad_card Ds T hT (fun D hd=>hD D hd |>.ne_zero) hhi) <| by positivity) <| by field_simp

end

def ShellBound (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C ε : ℝ) : Prop := ∀(s : Source ι) (v : Source κ) (Ds : EisIdeals),
      (∀D∈Ds,Squarefree D) → ∀T Z r : ℝ,1≤T → 1<Z →
      (∀D∈Ds,T≤𝒩 D) → (∀D∈Ds,𝒩 D<2*T) →
      (∑D∈Ds,∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r) ≤
        C*(2*T)^(2*ε)*Z^(v.allowance Z-r)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform_subset_shell
    (ε : ℝ) (hε : 0<ε) : ∃C : ℝ,0<C ∧ ∀J L : Finset ι,ShellBound J L C ε := by
  have he (p : Finset ι×Finset ι) :=
    actual_exceptional_shell (ι:=p.1) (κ:=p.2) (Fintype.card ι)
      (by simpa using Finset.card_le_univ p.1) (by simpa using Finset.card_le_univ p.2) ε hε
  choose C hC hbound using he
  let B := 1+∑p : Finset ι×Finset ι,C p
  have hs : 0≤∑p : Finset ι×Finset ι,C p := Finset.sum_nonneg fun p _=>hC p |>.le
  refine ⟨B,by linarith,?_⟩
  intro J L s v Ds hD T Z r hT hZ hlo hhi
  have hc : C (J,L)≤B := by
    have hp := Finset.single_le_sum (fun p _=>hC p |>.le) <| Finset.mem_univ (J,L)
    dsimp [B]; linarith
  exact hbound (J,L) s v Ds hD T Z r hT hZ hlo hhi |>.trans
    <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc <| Real.rpow_nonneg (by linarith) _) <| Real.rpow_nonneg (by linarith) _

theorem exceptional_shell_subpower
    (lo hi : ι→ℝ) (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C : ℝ,0<C ∧ ∀(J L : Finset ι) (s : Source J) (v : Source L),
      (∀i:L,v.lo i=lo i) → (∀i:L,v.hi i=hi i) →
      ∀Ds : EisIdeals,(∀D∈Ds,Squarefree D) → ∀T Z r : ℝ,
      1≤T → 1<Z → T≤Z^B →
      (∀D∈Ds,T≤𝒩 D) → (∀D∈Ds,𝒩 D<2*T) →
      (∑D∈Ds,∑a∈s.active D,∑b∈v.active D,exceptionalWeight s v D a b Z r)≤C*Z^(δ-r) := by
  let ε := δ/(2*(B+1))
  have hε : 0<ε := div_pos hδ <| by positivity
  have he : 2*B*ε≤δ := by
    have hh : ε*(2*(B+1))=δ := div_mul_cancel₀ δ <| by positivity
    nlinarith
  obtain ⟨C,hC,hbound⟩ := uniform_subset_shell (ι:=ι) ε hε
  let E := Real.exp <| ∑i,logWindow (lo i) (hi i)
  refine ⟨C*2^(2*ε)*E,by positivity,?_⟩
  intro J L s v hvlo hvhi Ds hD T Z r hT hZ hTZ hlo hhi
  have ht := zero_lt_one.trans_le hT
  have hz := zero_lt_one.trans hZ
  have hh := hbound J L s v Ds hD T Z r hT hZ hlo hhi
  have hv : Z^(v.allowance Z-r)≤E*Z^(-r) := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hZ.le
          <| sub_le_sub_right (subset_allowance L v lo hi hvlo hvhi Z hZ) r) <| by rw [sub_eq_add_neg,Real.rpow_add hz,numerical_allowance Z _ hZ]
  have hpow : T^(2*ε)≤Z^δ := by
    apply Real.rpow_le_rpow ht.le hTZ (by positivity) |>.trans
    rw [←Real.rpow_mul hz.le]
    exact Real.rpow_le_rpow_of_exponent_le hZ.le <| by nlinarith [he]
  apply hh.trans
  calc
    _≤_ := mul_le_mul_of_nonneg_left hv <| by positivity
    _ ≤ C*2^(2*ε)*E*Z^δ*Z^(-r) :=
      le_of_eq_of_le (by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) ht.le]; ring) <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow <| by positivity) <| by positivity
    _=_ := by rw [mul_assoc,←Real.rpow_add hz]; rfl

end OAI.SevenEighths.CenteredMomentExceptionalAllocationShell

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalCount
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentCanonicalFirst CenteredMomentSecondCanonical
open UniqueFactorizationMonoid

variable (C D:EisIdeal)

lemma common_prime_dvd_left (P:CommonIndex C D) : P.val∣C :=
  dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1

lemma common_prime_prime (hC:Supported C) (P:CommonIndex C D) :
    Prime ⟮commonPrime C D P⟯ := by
  rw [commonPrime_span C D hC P]
  exact prime_of_normalized_factor _ <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1

end OAI.SevenEighths.CenteredMomentSecondExceptionalCount

namespace OAI.SevenEighths.CenteredMomentExceptionalCappedAmplitude
open scoped Classical ContDiff
open HeckeFamily CenteredMomentHeckeHeight CenteredMomentHeckeSlots CenteredMomentCounting

section
variable (η : Character) (m A z : HeckeO)

theorem rowTwistedSum_absolute (W : ℝ→ℂ)
    (b M t X : ℝ) (hb : 0≤b) (hM : 0≤M) (hX : 0<X)
    (hs : Function.support W⊆Set.Iic b) (hW : ∀x,‖W x‖≤M) :
    ‖rowTwistedSum η m A z W t X‖≤128*b*M*X := by
  have hh := norm_tsum_ideal_ball
    (fun I => idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*(A*z)) I*
      (Ideal.absNorm I:ℂ)^(Complex.I*t)*W (𝒩 I/X)) (b*X) M
    (mul_nonneg hb hX.le) hM (by
      change idealCoeff η (0:HeckeIdeal)*_*_*_=0
      rw [map_zero,zero_mul,zero_mul,zero_mul]) (by
      intro I
      by_cases hI : I=0
      · subst I; simpa only [map_zero,zero_mul,mul_zero,norm_zero] using hM
      · rw [norm_mul]
        exact mul_le_mul (row_twisted_coefficient_norm η m A z t I hI) (hW _)
          (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul M) fun I hI => div_le_iff₀ hX |>.mp <| hs <| right_ne_zero_of_mul hI
  exact hh.trans_eq <| by ring

theorem normalized_rectangle_absolute (W₁ W₂ : ℝ→ℂ) (b₁ b₂ M₁ M₂ : ℝ)
    (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (hs₁ : Function.support W₁⊆Set.Iic b₁) (hs₂ : Function.support W₂⊆Set.Iic b₂)
    (hW₁ : ∀x,‖W₁ x‖≤M₁) (hW₂ : ∀x,‖W₂ x‖≤M₂)
    (t X₁ X₂ Y₁ Y₂ T : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂)
    (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hpX : X₁*X₂=T) (hpY : Y₁*Y₂=T) :
    ‖(Real.sqrt T:ℂ)⁻¹ *
      (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂-
       rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂)‖≤
      2*(128*b₁*M₁)*(128*b₂*M₂)*Real.sqrt T := by
  have hT := hpX ▸ mul_pos hX₁ hX₂
  have hsq := Real.sqrt_pos.2 hT
  have hprod (U V : ℝ) (hU : 0<U) (hV : 0<V) :
      ‖rowTwistedSum η m A z W₁ t U*rowTwistedSum η m A z W₂ t V‖≤
        128*b₁*M₁*(128*b₂*M₂)*(U*V) := by
    rw [norm_mul]
    apply mul_le_mul (rowTwistedSum_absolute η m A z W₁ b₁ M₁ t U hb₁ hM₁ hU hs₁ hW₁)
      (rowTwistedSum_absolute η m A z W₂ b₂ M₂ t V hb₂ hM₂ hV hs₂ hW₂)
      (norm_nonneg _) (by positivity) |>.trans_eq
    ring
  have hraw := norm_sub_le
    (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂)
    (rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂) |>.trans
      <| add_le_add (hprod X₁ X₂ hX₁ hX₂) <| hprod Y₁ Y₂ hY₁ hY₂
  rw [hpX,hpY] at hraw
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hsq.le]
  apply mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hsq.le) |>.trans_eq
  have he := Real.sq_sqrt hT.le
  field_simp
  rw [he]
  ring

end

theorem max_raw_reduction (Z Rred r : ℝ) (hZ : 1<Z) (hR : 0<Rred) :
    max 1 (Z^r/Rred)=Z^max (r-Real.logb Z Rred) 0 := by
  have hz := zero_lt_one.trans hZ
  rw [show Z^r/Rred=Z^(r-Real.logb Z Rred) by
    rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' hR]]
  by_cases h : 0≤r-Real.logb Z Rred
  · rw [max_eq_left h,max_eq_right <| Real.one_le_rpow hZ.le h]
  · rw [max_eq_right <| le_of_not_ge h,Real.rpow_zero,
      max_eq_left <| Real.rpow_le_one_of_one_le_of_nonpos hZ.le <| le_of_not_ge h]

end OAI.SevenEighths.CenteredMomentExceptionalCappedAmplitude

namespace OAI.SevenEighths.CenteredMomentFixedQForcingCount
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge
open CenteredMomentForcing CenteredMomentChildRows CenteredMomentRankinRadical
open CenteredMomentSecondExceptionalCount CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondCanonicalLedger CenteredMomentSupport CenteredMomentSourceRow
open UniqueFactorizationMonoid IdealMobiusDivisorSum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (Q : Ideal Eis) (P : ι → Ideal Eis) (c d : ι → ℕ) (V : Finset ι)

def goodSet : Finset ι :=
  (forcingSet c d V).filter (fun i => IsCoprime Q (P i))

def excludedSet : Finset ι :=
  (forcingSet c d V).filter (fun i => ¬IsCoprime Q (P i))

def goodIdeal : Ideal Eis :=
  ∏ i ∈ goodSet Q P c d V, P i

def excludedIdeal : Ideal Eis :=
  ∏ i ∈ excludedSet Q P c d V, P i

end

section
variable (P : ι → Ideal Eis) (hp : ∀ i, Prime (P i))
include hp

omit [Fintype ι] [DecidableEq ι] in
lemma prime_product_squarefree
    (hinj : Function.Injective P) (S : Finset ι) : Squarefree (∏ i ∈ S, P i) := by
  simpa [forcingIdeal, forcingSet] using
    forcingIdeal_squarefree P hp hinj (fun _ => 1) (fun _ => 1) S

omit [Fintype ι] [DecidableEq ι] in
lemma prime_product_mem
    (S : Finset ι) (R : Ideal Eis) (hR : R ∈ normalizedFactors (∏ i ∈ S, P i)) :
    ∃ i ∈ S, R = P i := by
  simpa [forcingIdeal, forcingSet] using
    forcing_prime_mem P hp (fun _ => 1) (fun _ => 1) S R (by
      simpa [forcingIdeal, forcingSet] using hR)

end

section
variable (Q : Ideal Eis) (P : ι → Ideal Eis)

section
variable (hp : ∀ i, Prime (P i))
include hp

section
variable (hinj : Function.Injective P) (c d : ι → ℕ) (V : Finset ι)

include hinj in
omit [Fintype ι] [DecidableEq ι] in
lemma goodIdeal_squarefree :
    Squarefree (goodIdeal Q P c d V) :=
  prime_product_squarefree P hp hinj _

omit [Fintype ι] [DecidableEq ι] in
lemma goodIdeal_ne_zero : goodIdeal Q P c d V ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero)

end

lemma good_valuation_two
    (hinj : Function.Injective P) (c d : ι → ℕ) (V : Finset ι) (i : ι)
    (hi : i ∈ goodSet Q P c d V) :
    CenteredExceptionalCount.valuation (movingIdeal P c d V) (P i) = 2 :=
  forcing_valuation_two P hp hinj c d V i (Finset.mem_filter.mp hi).1

end

omit [Fintype ι] [DecidableEq ι] in
lemma forcing_split (c d : ι → ℕ) (V : Finset ι) :
    goodIdeal Q P c d V * excludedIdeal Q P c d V = forcingIdeal P c d V := Finset.prod_filter_mul_prod_filter_not _ _ _

end

lemma prime_dvd_of_not_coprime (Q P : Ideal Eis) (hP : Prime P) (h : ¬IsCoprime Q P) : P ∣ Q := by
  let := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  have hs : Q ⊔ P ≠ ⊤ := by simpa only [Ideal.isCoprime_iff_sup_eq] using h
  exact Ideal.dvd_iff_le.mpr (le_sup_left.trans_eq (Ideal.IsMaximal.eq_of_le inferInstance hs le_sup_right).symm)

section
variable (Q : Ideal Eis) (hQ : Q ≠ 0) (P : ι → Ideal Eis) (hp : ∀ i, Prime (P i))
  (hinj : Function.Injective P) (c d : ι → ℕ) (V : Finset ι)
include hQ hp hinj

omit [Fintype ι] [DecidableEq ι] in
lemma excludedIdeal_dvd_radical : excludedIdeal Q P c d V ∣ commonRadical Q Q := by
  apply (CenteredMomentDivisorAllocation.squarefree_dvd_iff _ _
    (prime_product_squarefree P hp hinj _)).mpr
  intro R hR
  obtain ⟨i,hi,rfl⟩ := prime_product_mem P hp _ R (Multiset.mem_toFinset.mp hR)
  have hm : P i ∈ IdealMobiusDivisorSum.primeSupport Q := by
    simpa only [IdealMobiusDivisorSum.primeSupport, Multiset.mem_toFinset, mem_normalizedFactors_iff hQ,
      hp i, true_and] using (prime_dvd_of_not_coprime Q (P i) (hp i) (Finset.mem_filter.mp hi).2)
  exact Finset.dvd_prod_of_mem id (Finset.mem_inter.mpr ⟨hm,hm⟩)

omit [Fintype ι] [DecidableEq ι] in
lemma forcing_dvd_good_mul_radical :
    forcingIdeal P c d V ∣ goodIdeal Q P c d V * commonRadical Q Q := by
  rw [←forcing_split Q P c d V]
  exact mul_dvd_mul_left _ (excludedIdeal_dvd_radical Q hQ P hp hinj c d V)

omit [Fintype ι] [DecidableEq ι] in
lemma forcing_norm_le :
    (Ideal.absNorm (forcingIdeal P c d V) : ℝ) ≤
      (Ideal.absNorm (goodIdeal Q P c d V) : ℝ) * Ideal.absNorm (commonRadical Q Q) := by
  have hd := map_dvd Ideal.absNorm (forcing_dvd_good_mul_radical Q hQ P hp hinj c d V)
  have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero (goodIdeal_ne_zero Q P hp c d V) (commonRadical_ne_zero Q Q)))) hd
  exact_mod_cast (show Ideal.absNorm (forcingIdeal P c d V) ≤
    Ideal.absNorm (goodIdeal Q P c d V) * Ideal.absNorm (commonRadical Q Q) by simpa using hh)

end

lemma fixed_radical_power_loss (Z M f g r : ℝ) (hZ : 1 < Z)
    (hf : 0 < f) (hg : 0 < g) (hr : 0 < r) (hfg : f ≤ g*r) :
    Z ^ ((M-4*Real.logb Z g)/6) ≤
      r^(2/3:ℝ) * Z^((M-4*Real.logb Z f)/6) := by
  have hz := zero_lt_one.trans hZ
  have hl := Real.logb_le_logb_of_le hZ hf hfg
  rw [Real.logb_mul hg.ne' hr.ne'] at hl
  calc
    _ ≤ Z^(Real.logb Z r*(2/3)+(M-4*Real.logb Z f)/6) :=
      Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
    _ = _ := by
      rw [Real.rpow_add hz,Real.rpow_mul hz.le,Real.rpow_logb hz hZ.ne' hr]

variable (p : ι → Eis) (hp : ∀ i, Prime (Ideal.span {p i}))
  (hinj : Function.Injective (Ideal.span {p ·})) (c d : ι → ℕ) (V : Finset ι) (η : Character)
  (χ : RayFourExpansion.RayCharacter) (C D : Ideal Eis) (hC : Supported C)
  (U : Finset (CommonIndex C D)) (Q : Ideal Eis) (hQ0 : Q ≠ 0) (hQ : Q ≠ ⊤)
  (hQ72 : Q ≤ Ideal.span {(72 : Eis)})
include hQ0 hQ hQ72

include hp hinj in
theorem actual_forcing_exceptional_count_fixedQ
    (m e : Eis) (hm : m ≠ 0) (hmLam : goodLambda ∣ m) (hm2 : (2 : Eis) ∣ m)
    (he : elementCoeff η e ≠ 0) (rows : Finset Eis) (hrows : ∀ z ∈ rows, z ≠ 0)
    (hex : ∀ z ∈ rows, CenteredExceptionalProfile.FixedInducingRow
      (childCharacter η χ) Q m (movingElement p c d V) z)
    (hgood : ∀ i ∈ forcingSet c d V,
      goodLambda ∉ Ideal.span {p i} ∧ (2 : Eis) ∉ Ideal.span {p i} ∧
      Ideal.span {p i} ∣ Ideal.span {e})
    (Z Cr M : ℝ) (hZ : 1 < Z) (hCr : 0 ≤ Cr)
    (hN : ∀ z ∈ rows, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Cr * Z ^ M) :
    (rows.card : ℝ) ≤ (Ideal.absNorm (commonRadical Q Q):ℝ)^(2/3:ℝ) *
      (768 * (6 : ℝ) ^ (normalizedFactors Q).toFinset.card * Cr^(1/6:ℝ) *
        Z^((M-4*Real.logb Z (Ideal.absNorm
          (forcingIdeal (Ideal.span {p ·}) c d V):ℝ))/6)) := by
  let P := fun i => Ideal.span {p i}
  let G := goodIdeal Q P c d V
  have hA : movingElement p c d V ≠ 0 := by
    apply Ideal.span_singleton_eq_bot.not.mp
    rw [movingElement_span]
    exact movingIdeal_ne_zero _ hp c d V
  have hGn := CenteredExceptionalCount.norm_pos (goodIdeal_ne_zero Q P hp c d V)
  have hb := separated_exceptional_count η χ Q hQ0 hQ hQ72
    m (movingElement p c d V) e hm hA hmLam hm2 he rows hrows hex G
    (goodIdeal_squarefree Q P hp hinj c d V) (by
      intro R hR
      obtain ⟨i,hi,rfl⟩ := prime_product_mem P hp (goodSet Q P c d V) R hR
      obtain ⟨hif,hQi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hl,h2,hd⟩ := hgood i hif
      refine ⟨hl,h2,hQi,hd,?_⟩
      rw [movingElement_span,good_valuation_two Q P hp hinj c d V i hi])
    Z Cr M (2*Real.logb Z (Ideal.absNorm G:ℝ)) (zero_lt_one.trans hZ) hCr (by
      rw [show (2*Real.logb Z (Ideal.absNorm G:ℝ))/2=Real.logb Z (Ideal.absNorm G:ℝ) by ring,
        Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hGn]) hN
  have hb' : (rows.card:ℝ) ≤ 768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ)*
      Z^((M-4*Real.logb Z (Ideal.absNorm G:ℝ))/6) := by
    simpa only [show (M-2*(2*Real.logb Z (Ideal.absNorm G:ℝ)))/6 =
        (M-4*Real.logb Z (Ideal.absNorm G:ℝ))/6 by ring] using hb
  have hf : (0:ℝ) < Ideal.absNorm (forcingIdeal P c d V) := by
    apply CenteredExceptionalCount.norm_pos
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero)
  have hs := fixed_radical_power_loss Z M _ _ _ hZ hf hGn (CenteredExceptionalCount.norm_pos (commonRadical_ne_zero Q Q))
    (forcing_norm_le Q hQ0 P hp hinj c d V)
  apply hb'.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hs (by positivity)) (by ring)

include hC in
theorem actual_canonical_exceptional_count_fixedQ (hη : idealCoeff η C ≠ 0)
    (m : Eis) (hm : m ≠ 0) (hmLam : goodLambda ∣ m) (hm2 : (2 : Eis) ∣ m)
    (rows : Finset Eis) (hrows : ∀ z ∈ rows, z ≠ 0)
    (hex : ∀ z ∈ rows, CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z)
    (Z Cr M : ℝ) (hZ : 1 < Z) (hCr : 0 ≤ Cr)
    (hN : ∀ z ∈ rows, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Cr*Z^M) :
    (rows.card:ℝ) ≤ (Ideal.absNorm (commonRadical Q Q):ℝ)^(2/3:ℝ)*
      (768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ)*
        Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D => P.val)
          (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U)):ℝ))/6)) := by
  have he : elementCoeff η (primaryGenerator C) ≠ 0 := by
    rw [←idealCoeff_span η (supported_primaryGenerator_ne_zero C hC),primary_span_supported C hC]
    exact hη
  have hb := actual_forcing_exceptional_count_fixedQ (commonPrime C D) (common_prime_prime C D hC) (by
    simpa only [commonPrime_span C D hC] using
      (Subtype.val_injective : Function.Injective (fun P:CommonIndex C D => P.val)))
    (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U) η χ
    Q hQ0 hQ hQ72 m (primaryGenerator C) hm hmLam hm2 he rows hrows hex (by
      intro P _
      rw [commonPrime_span C D hC P]
      refine ⟨common_good C D hC P,CanonicalRowCompletion.good_odd_prime_two_not_mem _
        (common_odd C D hC P),?_⟩
      rw [primary_span_supported C hC]
      exact common_prime_dvd_left C D P) Z Cr M hZ hCr hN
  simpa only [commonPrime_span C D hC] using hb

end OAI.SevenEighths.CenteredMomentFixedQForcingCount

namespace OAI.SevenEighths.CenteredMomentAllocatedCenteredCapped
open scoped Classical ContDiff
open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentDivisorExtraction
open CenteredMomentDivisorRectangle
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (L:EisIdeal) (a:Allocation L (Finset.univ:Finset (ι⊕Fin 2))) (P:ι→ℝ)

section
variable (hP:∀i,1≤P i)
include hP

lemma plain_norm_le_reduction (j:Fin 2):
    𝒩 (selectedPlain L a j)≤formalReductionFactor L a P:=by
  have hN (k:Fin 2):(1:ℝ)≤Ideal.absNorm (selectedPlain L a k):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| selectedDivisor_ne_zero L Finset.univ a <| Sum.inr k
  have hh:𝒩 (selectedPlain L a j)≤selectedNorm L a:=by
    fin_cases j
    · exact le_mul_of_one_le_right (by positivity) <| hN 1
    · exact le_mul_of_one_le_left (by positivity) <| hN 0
  exact hh.trans <| le_mul_of_one_le_right (selectedNorm_pos L a).le
    <| Finset.one_le_prod₀ fun i _=>hP i

lemma allocated_lower (Z r X:ℝ) (hZ:0<Z) (hX:Z^r≤X) (j:Fin 2):
    Z^r/formalReductionFactor L a P≤X/𝒩 (selectedPlain L a j):=by
  have hn:(0:ℝ)<Ideal.absNorm (selectedPlain L a j):=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| selectedDivisor_ne_zero L Finset.univ a <| Sum.inr j
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hZ.le _) hn
    (plain_norm_le_reduction L a P hP j) |>.trans <| div_le_div_of_nonneg_right hX hn.le

end

lemma remaining_volume (hP:∀i,0<P i) (T:ℝ):
    (T/selectedNorm L a)*(∏i:liveIndices L a,P i)=
      (T*∏i,P i)/formalReductionFactor L a P:=by
  rw [Finset.prod_coe_sort]
  apply (eq_div_iff (mul_pos (selectedNorm_pos L a) <| Finset.prod_pos fun i _=>hP i).ne').mpr
  apply raw_scale_identity

end OAI.SevenEighths.CenteredMomentAllocatedCenteredCapped
