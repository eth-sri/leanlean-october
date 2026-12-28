module

public import OAI.NumberTheory.DirichletL.CenteredExceptionalCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CenteredExceptionalCount IdealMobiusDivisorSum

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (F : Finset O)

def lowGramRemainders  :=
  F.image (fun z=>sixthRemainder (Ideal.span {z}))

lemma lowGramRemainders_nonzero (R) (hR : R∈lowGramRemainders F) : R≠0 := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hR
  exact sixthRemainder_ne_zero _

end

theorem lowGramExceptional_count (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀G : Id,G≠0→∀F : Finset O,∀H : ℝ,0≤H→
      (∀z∈F,z≠0)→
      (∀z∈F,∀P∉primeSupport G,valuation (Ideal.span {z}) P%6=0)→
      (∀z∈F, Ideal.absNorm (Ideal.span {z}) ≤H)→
      F.card ≤C* Ideal.absNorm G ^ε*H^(1/6:ℝ) := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound (ε/3) (by positivity)
  refine ⟨768*C^3,by positivity,?_⟩
  intro G hG F H hH hF hres hN
  have hp : 6^(primeSupport G).card≤C^3* Ideal.absNorm G ^ε := by
    calc
      _ ≤ ((2:ℝ)^3)^(primeSupport G).card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2:ℝ)^(primeSupport G).card)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hb G hG) 3
      _ = _ := by
        rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg (Ideal.absNorm G))]
        congr 2
        norm_num
  apply (show (F.card:ℝ)≤768*(6:ℝ)^(primeSupport G).card*H^(1/6:ℝ) by
      calc
        _ ≤ _ := element_count_remainder_family F (lowGramRemainders F)
              (lowGramRemainders_nonzero F) H hH hF (fun z hz=>Finset.mem_image.mpr ⟨z,hz,rfl⟩) hN
        _ ≤ ∑_R∈lowGramRemainders F,768*H^(1/6:ℝ) := by
          apply Finset.sum_le_sum
          intro R hR
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.rpow_le_rpow (div_nonneg hH (Nat.cast_nonneg _)) _ (by norm_num)
          exact div_le_self hH (norm_one_le (lowGramRemainders_nonzero F R hR))
        _ = (lowGramRemainders F).card*(768*H^(1/6:ℝ)) := by simp
        _ ≤ 6^(primeSupport G).card *(768*H^(1/6:ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast by
              have hlt (R : lowGramRemainders F) (P : Id) : valuation R.val P<6 := by
                obtain ⟨z,hz,he⟩ := Finset.mem_image.mp R.property
                rw [←he]
                exact sixthRemainder_valuation_lt _ _
              let code : lowGramRemainders F→ primeSupport G→Fin 6 := fun R P=>⟨valuation R.val P.val,hlt R P.val⟩
              simpa  using Fintype.card_le_of_injective code (by
                      intro R T he
                      apply Subtype.ext
                      apply ideal_eq_of_valuation_eq (lowGramRemainders_nonzero F R.val R.property)
                        (lowGramRemainders_nonzero F T.val T.property)
                      intro P
                      by_cases hp : P∈primeSupport G
                      · exact congrArg Fin.val (congrFun he ⟨P,hp⟩)
                      · obtain ⟨r,hr,her⟩ := Finset.mem_image.mp R.property
                        obtain ⟨t,ht,het⟩ := Finset.mem_image.mp T.property
                        rw [←her,←het,sixthRemainder_valuation,sixthRemainder_valuation,hres r hr P hp,hres t ht P hp])
        _ = _ := by ring).trans
  calc
    _ ≤ 768*(C^3* Ideal.absNorm G ^ε)*H^(1/6:ℝ) := by gcongr
    _ = _ := by ring
