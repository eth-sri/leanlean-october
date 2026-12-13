module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedActual
public import OAI.NumberTheory.DirichletL.Hecke.DeletionReciprocal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeSelectedPrimeSums
open scoped Classical

lemma finite_ideal_count (S : EisIdeals) (H : ℝ) (hH : 0≤H)
    (hS : ∀I∈S,I≠0) (hN : ∀I∈S,𝒩 I≤H) :
    (S.card:ℝ)≤128*H := by
  by_cases hh : 1≤H
  · exact DescentFiberCost.finite_ideal_count_real S H hh hS hN
  · have he : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      have hp : (1:ℝ)≤Ideal.absNorm I := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| hS I hI
      have := hN I hI
      linarith
    simp only [he,Finset.card_empty,Nat.cast_zero]
    positivity

lemma ramified_card_bound (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ, 0<C ∧ ∀ (U : EisIdeal), U≠0 → ∀S : EisIdeals,
      ((S.filter (·∣U)).card:ℝ)≤C*𝒩 U^eps := by
  obtain ⟨C,hC,hb⟩ := IdealDivisorBound.ideal_divisor_small_power eps heps
  refine ⟨C,hC,?_⟩
  intro U hU S
  apply (show ((S.filter (·∣U)).card:ℝ)≤(IdealMobiusDivisorSum.idealDivisors U).card from ?_).trans <| hb U hU
  exact_mod_cast Finset.card_le_card (show S.filter (·∣U)⊆IdealMobiusDivisorSum.idealDivisors U from fun P hP => IdealMobiusDivisorSum.mem_idealDivisors hU |>.mpr (Finset.mem_filter.mp hP).2)

section
variable (a b r : ℝ)

def annularPower : ℝ := max (a^r) <| b^r

lemma annularPower_nonneg (ha : 0<a) : 0≤annularPower a b r :=
  Real.rpow_nonneg ha.le _ |>.trans <| le_max_left _ _

end

lemma annular_rpow (a b P q r : ℝ) (ha : 0<a) (hb : 0<b) (hP : 0<P)
    (hqa : a*P≤q) (hqb : q≤b*P) : q^r≤annularPower a b r*P^r := by
  have hq := mul_pos ha hP |>.trans_le hqa
  by_cases hr : 0≤r
  · exact le_trans (Real.rpow_le_rpow hq.le hqb hr) <| le_of_eq_of_le (Real.mul_rpow hb.le hP.le) <| mul_le_mul_of_nonneg_right (le_max_right _ _) <| Real.rpow_nonneg hP.le _
  · calc
      _ ≤ a^r*P^r := le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos (mul_pos ha hP) hqa <| by linarith) <| Real.mul_rpow ha.le hP.le
      _≤_ := mul_le_mul_of_nonneg_right (le_max_left _ _) <| Real.rpow_nonneg hP.le _

theorem annular_slot_majorant (eps a b r d : ℝ) (heps : 0<eps)
    (ha : 0<a) (hb : 0<b) (hd : d≤1) :
    ∃C : ℝ, 0<C ∧ ∀(U : EisIdeal), U≠0 → ∀P : ℝ, 1≤P →
    ∀S : EisIdeals, (∀I∈S,I≠0) →
      (∀I∈S,a*P≤𝒩 I ∧ 𝒩 I≤b*P) →
      (∑I∈S,𝒩 I^(r-1)*(if I∣U then 𝒩 I^d else 1))
        ≤C*𝒩 U^eps*P^r := by
  obtain ⟨D,hD,hdiv⟩ := ramified_card_bound eps heps
  let A := annularPower a b <| r-1
  let B := annularPower a b <| r-1+d
  have hA : 0≤A := annularPower_nonneg a b _ ha
  have hB : 0≤B := annularPower_nonneg a b _ ha
  refine ⟨1+128*b*A+D*B,by positivity,?_⟩
  intro U hU P hP S hS hSP
  have hP0 : 0<P := by linarith
  have hU1 : (1:ℝ)≤Ideal.absNorm U := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hU
  have hUpow := Real.one_le_rpow hU1 heps.le
  have hq (I : EisIdeal) (hI : I∈S) : 0<𝒩 I :=
    mul_pos ha hP0 |>.trans_le (hSP I hI).1
  have hc := finite_ideal_count S (b*P) (by positivity) hS fun I hI=>hSP I hI |>.2
  have heP : P*P^(r-1)=P^r := by
    trans P ^ᵣ 1*P^(r-1)
    · rw [Real.rpow_one]
    · rw [←Real.rpow_add hP0];simp
  have hfirst : (∑I∈S,𝒩 I^(r-1))≤128*b*A*P^r := by
    calc
      _≤∑_I∈S,A*P^(r-1) := Finset.sum_le_sum fun I hI=>annular_rpow a b P _ _ ha hb hP0 (hSP I hI).1 (hSP I hI).2
      _=(S.card:ℝ)*(A*P^(r-1)) := by simp
      _≤_ := mul_le_mul_of_nonneg_right hc <| by positivity
      _=128*b*A*(P*P^(r-1)) := by ring
    rw [heP]
  have hsecond : (∑I∈S.filter (·∣U),𝒩 I^(r-1+d))≤
      D*B*𝒩 U^eps*P^r := by
    have hpP : P^(r-1+d)≤P^r := Real.rpow_le_rpow_of_exponent_le hP <| by linarith
    calc
      _≤∑_I∈S.filter (·∣U),B*P^(r-1+d) := by
        apply Finset.sum_le_sum
        intro I hI
        exact annular_rpow a b P _ _ ha hb hP0 (hSP I (Finset.mem_filter.mp hI).1).1 (hSP I (Finset.mem_filter.mp hI).1).2
      _=((S.filter (·∣U)).card:ℝ)*(B*P^(r-1+d)) := by simp
      _≤D*𝒩 U^eps*(B*P^r) := by
        gcongr
        exact hdiv U hU S
      _=_ := by ring
  have hsum : (∑I∈S,𝒩 I^(r-1)*(if I∣U then 𝒩 I^d else 1))≤
      (∑I∈S,𝒩 I^(r-1))+
        ∑I∈S.filter (·∣U),𝒩 I^(r-1+d) := by
    rw [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro I hI
    split_ifs
    · rw [←Real.rpow_add <| hq I hI]
      exact le_add_of_nonneg_left <| by positivity
    · simp
  apply hsum.trans
  have hup : 128*b*A*P^r≤128*b*A*𝒩 U^eps*P^r := by
    nlinarith [mul_nonneg (show 0≤128*b*A*P^r by positivity) (show 0≤𝒩 U^eps-1 by linarith)]
  nlinarith [mul_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ)≤Ideal.absNorm U) eps) (Real.rpow_nonneg hP0.le r)]

variable (eps a b r d B K : ℝ) (heps : 0<eps) (ha : 0<a) (hb : 0<b) (hd : d≤1) (hB : 0≤B)
  (hK : 0≤K)
include heps ha hb hd hB hK

theorem weighted_slot_bound :
    ∃C : ℝ, 0<C ∧ ∀(U : EisIdeal), U≠0 → ∀P : ℝ, 1≤P →
    ∀(S : EisIdeals), (∀I∈S,I≠0) → ∀(W : ℝ→ℂ),
      Function.support W⊆Set.Icc a b → (∀y,‖W y‖≤B) →
    ∀(G : EisIdeal→ℂ), (∀I∈S,‖G I‖≤K*(if I∣U then 𝒩 I^d else 1)) →
    ∀z : ℂ, z.re=r →
      (∑I∈S,‖W (𝒩 I/P)*(Ideal.absNorm I:ℂ)^(z-1)*G I‖)
        ≤C*𝒩 U^eps*P^r := by
  obtain ⟨C,hC,hmajor⟩ := annular_slot_majorant eps a b r d heps ha hb hd
  refine ⟨(B*K+1)*C,by positivity,?_⟩
  intro U hU P hP S hS W hWS hWB G hG z hz
  have hP0 : 0<P := by linarith
  let T := S.filter fun I=>W (𝒩 I/P)≠0
  have hTS : T⊆S := Finset.filter_subset _ _
  have hbounds (I : EisIdeal) (hI : I∈T) : a*P≤𝒩 I ∧ 𝒩 I≤b*P := by
    have ht := hWS <| show 𝒩 I/P∈Function.support W from (Finset.mem_filter.mp hI).2
    exact ⟨le_div_iff₀ hP0 |>.mp ht.1,div_le_iff₀ hP0 |>.mp ht.2⟩
  have he : (∑I∈S,‖W (𝒩 I/P)*(Ideal.absNorm I:ℂ)^(z-1)*G I‖)=
      ∑I∈T,‖W (𝒩 I/P)*(Ideal.absNorm I:ℂ)^(z-1)*G I‖ := by
    symm
    apply Finset.sum_subset hTS
    intro I hI hn
    simp only [show W (𝒩 I/P)=0 by
      by_contra hh
      exact hn <| Finset.mem_filter.mpr ⟨hI,hh⟩,zero_mul,norm_zero]
  rw [he]
  have hpoint (I : EisIdeal) (hI : I∈T) :
      ‖W (𝒩 I/P)*(Ideal.absNorm I:ℂ)^(z-1)*G I‖≤
        B*K*(𝒩 I^(r-1)*(if I∣U then 𝒩 I^d else 1)) := by
    have hc : ‖(Ideal.absNorm I:ℂ)^(z-1)‖=𝒩 I^(r-1) := by
      simpa only [Complex.ofReal_natCast,Complex.sub_re,Complex.one_re,hz] using
        Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos ha hP0 |>.trans_le (hbounds I hI).1) <| z-1
    simp only [norm_mul,hc]
    calc
      _≤B*𝒩 I^(r-1)*(K*(if I∣U then 𝒩 I^d else 1)) := by
        gcongr
        · exact hWB _
        · exact hG I <| hTS hI
      _=_ := by ring
  calc
    _ ≤ B*K*∑I∈T,𝒩 I^(r-1)*(if I∣U then 𝒩 I^d else 1) :=
      le_of_le_of_eq (Finset.sum_le_sum hpoint) (Finset.mul_sum _ _ _).symm
    _≤_ := mul_le_mul_of_nonneg_left (hmajor U hU P hP T (fun I hI=>hS I <| hTS hI) hbounds) <| mul_nonneg hB hK
    _≤_ := by
      nlinarith [mul_nonneg (mul_nonneg hC.le <| Real.rpow_nonneg (by positivity : (0:ℝ)≤Ideal.absNorm U) eps)
        (Real.rpow_nonneg hP0.le r)]

lemma weighted_slot_bound_indexed :
    ∃C : ℝ, 0<C ∧ ∀{ι : Type*} (f : ι→EisIdeal), Function.Injective f →
    ∀(U : EisIdeal), U≠0 → ∀P : ℝ, 1≤P →
    ∀(S : Finset ι), (∀i∈S,f i≠0) → ∀(W : ℝ→ℂ),
      Function.support W⊆Set.Icc a b → (∀y,‖W y‖≤B) →
    ∀(G : ι→ℂ), (∀i∈S,‖G i‖≤K*(if f i∣U then 𝒩 (f i)^d else 1)) →
    ∀z : ℂ, z.re=r →
      (∑i∈S,‖W (𝒩 (f i)/P)*(Ideal.absNorm <| f i:ℂ)^(z-1)*G i‖)
        ≤C*𝒩 U^eps*P^r := by
  obtain ⟨C,hC,hmain⟩ := weighted_slot_bound eps a b r d B K heps ha hb hd hB hK
  refine ⟨C,hC,?_⟩
  intro ι f hf U hU P hP S hS W hWS hWB G hG z hz
  let G' := Function.extend f G fun _=>0
  have he (i : ι) : G' (f i)=G i := hf.extend_apply G (fun _=>0) i
  have hI (I : EisIdeal) (hI : I∈S.image f) : I≠0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
    exact hS i hi
  have hg (I : EisIdeal) (hI : I∈S.image f) :
      ‖G' I‖≤K*(if I∣U then 𝒩 I^d else 1) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
    rw [he]
    exact hG i hi
  have hh := hmain U hU P hP (S.image f) hI W hWS hWB G' hg z hz
  rw [Finset.sum_image hf.injOn] at hh
  simpa only [he] using hh

end OAI.SevenEighths.ProbeSelectedPrimeSums
