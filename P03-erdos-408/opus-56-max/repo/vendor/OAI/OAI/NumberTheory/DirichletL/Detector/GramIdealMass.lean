module

public import OAI.NumberTheory.DirichletL.Detector.GramFrequencyMass
public import OAI.NumberTheory.DirichletL.Detector.GramPrefactor

public section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbeGramCommon

open CompletedGauss RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma normalized_double_sum_bound (F G) (α V : SupportedIdeal→SupportedIdeal→ℂ)
    (hα : ∀C∈F,∀D∈G,‖α C D‖≤1) (p : ℝ) (hp : 0≤p) :
    ‖(p:ℂ)*(∑C∈F,∑D∈G,α C D*V C D)‖≤∑C∈F,∑D∈G,p*‖V C D‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  calc
    _≤_ := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _=>norm_sum_le _ _))) hp
    _≤p* ∑C∈F,∑D∈G,‖V C D‖ := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply Finset.sum_le_sum
      intro C hC
      apply Finset.sum_le_sum
      intro D hD
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hα C hC D hD) (norm_nonneg _)).trans_eq (one_mul _)
    _=_ := by simp only [Finset.mul_sum]

theorem canonical_nonexceptional_ideal_sum (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (A) (hA : 2<A) (a b) (ha : 0<a) (hab : a<b) :
    ∃(J : ℕ)(H₀ : Finset (ℕ×ℕ)),
      ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a b)(_hW : ContDiff ℝ ∞ W),
      ∃K : ℝ,0<K ∧ ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (F G : Finset SupportedIdeal)(E : SupportedIdeal→SupportedIdeal→Finset GramFrequency)
      (α : SupportedIdeal→SupportedIdeal→ℂ),
      (∀C∈F,∀D∈G,‖α C D‖≤1)→(∀C∈F,∀D∈G,∀k∈E C D,¬ExceptionalFrequency S hS C k)→
      ∀(U : SchwartzMap ℝ ℂ)(v P Y Q : ℝ),0<P→0<Y→0≤Q→
        ‖((Q/Y^3:ℝ):ℂ)*(∑C∈F,∑D∈G,α C D*∑k∈E C D,
          canonicalLatticeBlock S hS σ C k (primaryGenerator D.val) W U v
            ((Ideal.absNorm (Ideal.span {k.val}):ℝ)/(P/gramIdealNorm C))
            (Y/(gramIdealNorm C*gramIdealNorm D)))‖≤
        K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y)*P*
          (Y/((Ideal.absNorm (jointFixedModulus S hS):ℝ)*P))^(-1+δ) := by
  obtain ⟨J,H₀,hfreq⟩ := canonical_nonexceptional_frequency_sum A hA a b ha hab
  obtain ⟨L,hL,hideal⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ (A : ℕ), 1 ≤ A → ∀ (Λ : ℝ), 0 < Λ → ∀ (F G : Finset SupportedIdeal), ∑ I ∈ F, ∑ J ∈ G, gramIdealNorm I^(-2:ℝ) * gramIdealNorm J^(-2:ℝ) * min 1 ((gramIdealNorm I*gramIdealNorm J/Λ)^A) ≤ K*Λ^(-1+δ) by
      obtain ⟨C,hC,hb⟩ := supportedIdeal_rpow_finite_bound (-1-δ) (by linarith)
      refine ⟨C^2, by positivity, ?_⟩
      intro A hA Λ hΛ F G
      have hF := hb F
      have hG := hb G
      have hGn : 0 ≤ ∑ J ∈ G, gramIdealNorm J^(-1-δ) :=
        Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (gramIdealNorm_pos J).le _)
      calc
        _ ≤ _ :=
          Finset.sum_le_sum (fun I _ => Finset.sum_le_sum
            (fun J _ => show gramIdealNorm I ^ (-2:ℝ) * gramIdealNorm J ^ (-2:ℝ) * min 1 ((gramIdealNorm I*gramIdealNorm J/Λ)^A) ≤ Λ^(-1+δ) * (gramIdealNorm I^(-1-δ) * gramIdealNorm J^(-1-δ)) by
                have hi := gramIdealNorm_pos I
                have hj := gramIdealNorm_pos J
                have hm := show min 1 ((gramIdealNorm I*gramIdealNorm J/Λ)^A) ≤ (gramIdealNorm I*gramIdealNorm J/Λ)^(1 - δ) by
                    by_cases h : gramIdealNorm I*gramIdealNorm J/Λ ≤ 1
                    · apply (min_le_right _ _).trans
                      rw [← Real.rpow_natCast]
                      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h (show (1-δ:ℝ) ≤ A by
                            have hh : (1:ℝ) ≤ A := by exact_mod_cast hA
                            linarith)
                    · exact (min_le_left _ _).trans (Real.one_le_rpow (le_of_not_ge h) (by linarith))
                apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
                rw [Real.div_rpow (by positivity) hΛ.le,Real.mul_rpow hi.le hj.le,
                  div_eq_mul_inv,← Real.rpow_neg hΛ.le]
                have hi' : gramIdealNorm I^(-2:ℝ)*gramIdealNorm I^(1-δ)=gramIdealNorm I^(-1-δ) := by
                  rw [←Real.rpow_add hi]
                  congr 1
                  ring
                have hj' : gramIdealNorm J^(-2:ℝ)*gramIdealNorm J^(1-δ)=gramIdealNorm J^(-1-δ) := by
                  rw [←Real.rpow_add hj]
                  congr 1
                  ring
                grind))
        _ = Λ^(-1+δ)*((∑ I ∈ F, gramIdealNorm I^(-1-δ))*
            ∑ J ∈ G, gramIdealNorm J^(-1-δ)) := by
          simp only [Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
        _ ≤ Λ^(-1+δ)*C^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
        _ = _ := by ring
  refine ⟨J,H₀,?_⟩
  intro W hs hW
  obtain ⟨K,hK,hfreq⟩ := hfreq W hs hW
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro S hS σ F G E α hα hE U v P Y Q hP hY hQ
  let M : ℝ := Ideal.absNorm (jointFixedModulus S hS)
  have hM : 0<M := by dsimp [M];exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (jointFixedModulus_nonzero S hS))
  let V := fun C D=>∑k∈E C D,
    canonicalLatticeBlock S hS σ C k (primaryGenerator D.val) W U v
      (Ideal.absNorm (Ideal.span {k.val}) /(P/gramIdealNorm C)) (Y/(gramIdealNorm C*gramIdealNorm D))
  let B := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y)*P
  have ht (C D : SupportedIdeal) (hC : C∈F) (hD : D∈G) :
      Q/Y^3 *‖V C D‖≤B*(gramIdealNorm C^(-2:ℝ)*gramIdealNorm D^(-2:ℝ)*
        min 1 ((gramIdealNorm C*gramIdealNorm D/(Y/(M*P)))^A)) := by
    have hc := gramIdealNorm_pos C
    have hd := gramIdealNorm_pos D
    apply (mul_le_mul_of_nonneg_left (hfreq S hS σ C (E C D) (hE C hC D hD) (primaryGenerator D.val) U v
              (P/gramIdealNorm C) (Y/(gramIdealNorm C*gramIdealNorm D)) (by positivity) (by positivity)) (show 0≤Q/Y^3 by positivity)).trans_eq
    change Q/Y^3 *(K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*
      gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(P/gramIdealNorm C)*
      min 1 ((M*gramIdealNorm C*(P/gramIdealNorm C)/(Y/(gramIdealNorm C*gramIdealNorm D)))^A))=_
    calc
      _= K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J *
        (Q/Y^3 *gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(P/gramIdealNorm C)*
        min 1 ((M*gramIdealNorm C*(P/gramIdealNorm C)/(Y/(gramIdealNorm C*gramIdealNorm D)))^A)) := by ring
      _=_ := by rw [show Q/Y^3 *gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(P/gramIdealNorm C)* min 1 ((M*gramIdealNorm C*(P/gramIdealNorm C)/(Y/(gramIdealNorm C*gramIdealNorm D)))^A)= Q/Y *P*(gramIdealNorm C^(-2:ℝ)*gramIdealNorm D^(-2:ℝ)* min 1 ((gramIdealNorm C*gramIdealNorm D/(Y/(M*P)))^A)) by
          rw [show M* OAI.SevenEighths.ProbeGramCommon.gramIdealNorm C *(P/ OAI.SevenEighths.ProbeGramCommon.gramIdealNorm C)/(Y/(OAI.SevenEighths.ProbeGramCommon.gramIdealNorm C * OAI.SevenEighths.ProbeGramCommon.gramIdealNorm D))= OAI.SevenEighths.ProbeGramCommon.gramIdealNorm C * OAI.SevenEighths.ProbeGramCommon.gramIdealNorm D /(Y/(M*P)) by field_simp,Real.rpow_neg (gramIdealNorm_pos C).le,Real.rpow_neg (gramIdealNorm_pos D).le,Real.rpow_two,Real.rpow_two]
          field_simp];ring
  calc
    _≤∑C∈F,∑D∈G, Q/Y^3 *‖V C D‖ := normalized_double_sum_bound F G α V hα _ (by positivity)
    _≤∑C∈F,∑D∈G,B*(gramIdealNorm C^(-2:ℝ)*gramIdealNorm D^(-2:ℝ)*
        min 1 ((gramIdealNorm C*gramIdealNorm D/(Y/(M*P)))^A)) := Finset.sum_le_sum (fun C hC=>Finset.sum_le_sum (fun D hD=>ht C D hC hD))
    _=B* ∑C∈F,∑D∈G,gramIdealNorm C^(-2:ℝ)*gramIdealNorm D^(-2:ℝ)*
        min 1 ((gramIdealNorm C*gramIdealNorm D/(Y/(M*P)))^A) := by simp only [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (hideal A (by omega) _ (by positivity) F G) (by positivity)
    _=_ := by ring
