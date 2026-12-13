module

public import OAI.NumberTheory.DirichletL.CenteredExceptionalCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CenteredExceptionalCount IdealMobiusDivisorSum

section
variable (F : Finset Eis)

def lowGramRemainders : EisIdeals :=
  F.image fun z=>sixthRemainder ⟮z⟯

lemma lowGramRemainders_nonzero (R : EisIdeal) (hR : R∈lowGramRemainders F) : R≠0 := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hR
  exact sixthRemainder_ne_zero _

variable (G : EisIdeal) (H : ℝ) (hH : 0≤H) (hF : ∀z∈F,z≠0)
  (hres : ∀z∈F,∀P∉primeSupport G,valuation ⟮z⟯ P%6=0)
include hres

theorem lowGramRemainders_card :
    (lowGramRemainders F).card≤6^(primeSupport G).card := by
  have hlt (R : lowGramRemainders F) (P : EisIdeal) : valuation R.val P<6 := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp R.property
    rw [←he]
    exact sixthRemainder_valuation_lt _ _
  let code : lowGramRemainders F→primeSupport G→Fin 6 := fun R P=>⟨valuation R.val P.val,hlt R P.val⟩
  have hinj : Function.Injective code := by
    intro R T he
    apply Subtype.ext
    apply ideal_eq_of_valuation_eq (lowGramRemainders_nonzero F R.val R.property)
      <| lowGramRemainders_nonzero F T.val T.property
    intro P
    by_cases hp : P∈primeSupport G
    · exact congrArg Fin.val <| congrFun he ⟨P,hp⟩
    · obtain ⟨r,hr,her⟩ := Finset.mem_image.mp R.property
      obtain ⟨t,ht,het⟩ := Finset.mem_image.mp T.property
      rw [←her,←het,sixthRemainder_valuation,sixthRemainder_valuation,hres r hr P hp,hres t ht P hp]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using (Fintype.card_le_of_injective code hinj)

include hH hF in
theorem lowGramExceptional_raw_count
    (hN : ∀z∈F,𝒩 ⟮z⟯≤H) :
    (F.card:ℝ)≤768*(6:ℝ)^(primeSupport G).card*H ^ᵣ (1/6) := by
  calc
    _ ≤ ∑_R∈lowGramRemainders F,768*H ^ᵣ (1/6) :=
      le_trans (element_count_remainder_family F (lowGramRemainders F)
      (lowGramRemainders_nonzero F) H hH hF (fun z hz=>Finset.mem_image.mpr ⟨z,hz,rfl⟩) hN) <| by
      apply Finset.sum_le_sum
      intro R hR
      apply mul_le_mul_of_nonneg_left _ <| by norm_num
      apply Real.rpow_le_rpow (div_nonneg hH <| Nat.cast_nonneg _) _ <| by norm_num
      exact div_le_self hH <| norm_one_le <| lowGramRemainders_nonzero F R hR
    _ = (lowGramRemainders F).card*(768*H ^ᵣ (1/6)) := by simp
    _ ≤ (6:ℝ)^(primeSupport G).card*(768*H ^ᵣ (1/6)) := by
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      exact_mod_cast lowGramRemainders_card F G hres
    _ = _ := by ring

end

theorem lowGramExceptional_count (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀G : EisIdeal,G≠0→∀F : Finset Eis,∀H : ℝ,0≤H→
      (∀z∈F,z≠0)→
      (∀z∈F,∀P∉primeSupport G,valuation ⟮z⟯ P%6=0)→
      (∀z∈F,𝒩 ⟮z⟯≤H)→
      (F.card:ℝ)≤C*𝒩 G^ε*H ^ᵣ (1/6) := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/3) <| by positivity
  refine ⟨768*C^3,by positivity,?_⟩
  intro G hG F H hH hF hres hN
  have hp : (6:ℝ)^(primeSupport G).card≤C^3*𝒩 G^ε := by
    calc
      _ ≤ ((2:ℝ)^3)^(primeSupport G).card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2:ℝ)^(primeSupport G).card)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ _ :=
        le_of_le_of_eq (pow_le_pow_left₀ (by positivity) (hb G hG) 3) <| by
        rw [mul_pow,←Real.rpow_mul_natCast <| Nat.cast_nonneg <| Ideal.absNorm G]
        congr 2
        norm_num
  apply lowGramExceptional_raw_count F G H hH hF hres hN |>.trans
  calc
    _ ≤ 768*(C^3*𝒩 G^ε)*H ^ᵣ (1/6) := by gcongr
    _ = _ := by ring

end OAI.SevenEighths.ProbePhysical

namespace OAI.SevenEighths.ProbeGramFrequencySummation
open scoped Classical

section
variable (k : Eis)

def frequencyNorm : ℝ := Ideal.absNorm ⟮k⟯
lemma frequencyNorm_nonneg : 0 ≤ frequencyNorm k := Nat.cast_nonneg _

lemma frequencyNorm_one_le (hk : k ≠ 0) : 1 ≤ frequencyNorm k := by
  unfold frequencyNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr hk

end

theorem finite_weighted_of_count {α : Type*} (E : Finset α) (q : α → ℝ)
    (hq : ∀ x, 0 ≤ q x) (C d H : ℝ) (hC : 0 ≤ C) (hd : d ≤ 1) (hH : 0 < H)
    (hcount : ∀ F : Finset α, F ⊆ E → ∀ R : ℝ, 0 < R →
      (∀ x ∈ F, q x ≤ R) → (F.card : ℝ) ≤ C * R ^ d) :
    ∑ x ∈ E, (1 + q x / H) ^ᵣ (-2) ≤ 4 * C * H ^ d := by
  have hex (x : α) : ∃ n : ℕ, (2:ℝ)^n ≤ 1 + q x / H ∧
      1 + q x / H < (2:ℝ)^(n+1) :=
    exists_nat_pow_near (by linarith [div_nonneg (hq x) hH.le]) <| by norm_num
  let bin (x : α) : ℕ := Classical.choose <| hex x
  have hlo (x : α) : (2:ℝ)^bin x ≤ 1 + q x / H := Classical.choose_spec (hex x) |>.1
  have hhi (x : α) : 1 + q x / H < (2:ℝ)^(bin x+1) := Classical.choose_spec (hex x) |>.2
  have hbin (n : ℕ) :
      ∑ x ∈ E.filter (bin · = n), (1 + q x / H) ^ᵣ (-2) ≤
        2*C*H^d * (1/2:ℝ)^n := by
    let F := E.filter (bin · = n)
    have hcard : (F.card:ℝ) ≤ C * ((2:ℝ)^(n+1)*H)^d := by
      apply hcount F (Finset.filter_subset _ _) _ <| by positivity
      intro x hx
      have he := Finset.mem_filter.mp hx |>.2
      have hh := hhi x
      rw [he] at hh
      exact div_le_iff₀ hH |>.mp <| by linarith
    have hweight (x : α) (hx : x∈F) : (1+q x/H) ^ᵣ (-2) ≤ (1/4:ℝ)^n := by
      have hl := hlo x
      rw [Finset.mem_filter.mp hx |>.2] at hl
      apply Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num) |>.trans_eq
      rw [Real.rpow_neg <| by positivity, Real.rpow_two, ← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]
      norm_num
    have hp : ((2:ℝ)^(n+1))^d ≤ (2:ℝ)^(n+1) :=
      Real.rpow_le_self_of_one_le (one_le_pow₀ <| by norm_num) hd
    calc
      _ ≤ (F.card:ℝ)*(1/4:ℝ)^n := by
        apply Finset.sum_le_sum hweight |>.trans_eq
        simp
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hcard <| by positivity
      _ ≤ C*((2:ℝ)^(n+1)*H^d)*(1/4:ℝ)^n := by
        rw [Real.mul_rpow (by positivity) hH.le]
        gcongr
      _ = 2*C*H^d*((2:ℝ)^n*(1/4:ℝ)^n) := by ring
    rw [←mul_pow]; norm_num
  have hsum : (∑ x∈E,(1+q x/H) ^ᵣ (-2)) =
      ∑ n∈E.image bin, ∑ x∈E.filter (bin ·=n), (1+q x/H) ^ᵣ (-2) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩) _
  rw [hsum]
  apply Finset.sum_le_sum (fun n _=>hbin n) |>.trans
  apply Summable.sum_le_tsum _ (by intro n _; positivity) (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1) |>.mul_left <| 2*C*H^d) |>.trans_eq
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)]
  ring

theorem nonzero_frequency_count (E : Finset Eis) (R : ℝ) (hR : 0 < R)
    (hE : ∀ k∈E, k≠0) (hN : ∀ k∈E, frequencyNorm k≤R) :
    (E.card:ℝ) ≤ 128*R := by
  by_cases hr : 1≤R
  · apply DescentFiberCost.finite_element_count_real E R hr
    intro k hk
    simpa only [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,frequencyNorm]
      using hN k hk
  · have he := Finset.eq_empty_iff_forall_notMem.mpr <| by
      intro k hk
      have hh := frequencyNorm_one_le k <| hE k hk
      have hb := hN k hk
      linarith
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

theorem frequency_weighted_sum :
    ∃ K : ℝ, 0<K ∧ ∀ (E : Finset Eis) (H : ℝ), 0<H →
      (∀ k∈E,k≠0) →
      ∑ k∈E,(1+frequencyNorm k/H) ^ᵣ (-2) ≤ K*H := by
  refine ⟨512,by norm_num,?_⟩
  intro E H hH hE
  have hh := finite_weighted_of_count E frequencyNorm frequencyNorm_nonneg
    128 1 H (by norm_num) (by norm_num) hH <| by
      intro F hFE R hR hN
      simpa using nonzero_frequency_count F R hR (fun k hk=>hE k <| hFE hk) hN
  norm_num only [Real.rpow_one,show (4:ℝ)*128=512 by norm_num] at hh
  exact hh

theorem exceptional_frequency_weighted_sum (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ G : EisIdeal, G≠0 → ∀ (E : Finset Eis) (H : ℝ), 0<H →
      (∀ k∈E,k≠0) →
      (∀ k∈E,∀ P∉IdealMobiusDivisorSum.primeSupport G,
        CenteredExceptionalCount.valuation ⟮k⟯ P % 6=0) →
      ∑ k∈E,(1+frequencyNorm k/H) ^ᵣ (-2) ≤
        K*𝒩 G^ε*H ^ᵣ (1/6) := by
  obtain ⟨C,hC,hcount⟩ := ProbePhysical.lowGramExceptional_count ε hε
  refine ⟨4*C,by positivity,?_⟩
  intro G hG E H hH hE hres
  have hh := finite_weighted_of_count E frequencyNorm frequencyNorm_nonneg
    (C*𝒩 G^ε) (1/6) H (by positivity) (by norm_num) hH fun F hFE R hR hN => hcount G hG F R hR.le (fun k hk=>hE k <| hFE hk)
        (fun k hk=>hres k <| hFE hk) hN
  convert hh using 1
  ring

end OAI.SevenEighths.ProbeGramFrequencySummation
