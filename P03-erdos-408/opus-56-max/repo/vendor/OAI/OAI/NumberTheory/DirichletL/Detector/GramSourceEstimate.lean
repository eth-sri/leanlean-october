module

public import OAI.NumberTheory.DirichletL.Detector.GramTruncation

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem original_source_truncation_bound (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (hε : 0<ε) (hε1 : ε<1/6) (a b M₀) (ha : 0<a) (hab : a<b) (hM₀ : 0≤M₀)
    (W) (hcompact : HasCompactSupport W) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (hWM : ∀x,‖W x‖≤M₀) :
    ∃(J : ℕ)(H₁ H₂ : Finset (ℕ×ℕ))(K₁ K₂ : ℝ),0<K₁ ∧ 0<K₂ ∧
      ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→∀(σ : RayRing)
      (F : Finset SupportedIdeal)(E : Finset GramFrequency)(U : SchwartzMap ℝ ℂ)
      (v Y Q : ℝ)(hY : 0<Y),0<Q→
      ‖sourceTruncation S hS σ F E W hcompact Y Q hY U v‖≤
        K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*(Q/Y)*(Y^2/Q)*
          (Y/((Ideal.absNorm (jointFixedModulus S hS):ℝ)*(Y^2/Q)))^(-1+δ)+
        K₂*H₂.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Q/Y)*
          (Ideal.absNorm (jointFixedModulus S hS):ℝ)^ε*(Y^2/Q)^(1/6:ℝ) := by
  obtain ⟨J,H₁,hgood⟩ := canonical_nonexceptional_ideal_sum δ hδ hδ1 3 (by norm_num) a b ha hab
  obtain ⟨K₁,hK₁,hgood⟩ := hgood W hs hW
  obtain ⟨H₂,K₂,hK₂,hbadbound⟩ := show ∃H₀ : Finset (ℕ×ℕ),∃K : ℝ,0<K ∧ ∀(W : ℝ→ℂ)(_hcompact : HasCompactSupport W), Function.support W⊆Set.Icc a b →(∀x,‖W x‖≤M₀)→ ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing) (F G : Finset SupportedIdeal)(E : SupportedIdeal→SupportedIdeal→Finset GramFrequency) (α : SupportedIdeal→SupportedIdeal→ℂ), (∀C∈F,∀D∈G,‖α C D‖≤1)→(∀C∈F,∀D∈G,∀k∈E C D,ExceptionalFrequency S hS C k)→ ∀(U : SchwartzMap ℝ ℂ)(v P Y Q : ℝ),0<P→0<Y→0≤Q→ ‖((Q/Y^3:ℝ):ℂ)*(∑C∈F,∑D∈G,α C D*∑k∈E C D, canonicalLatticeBlock S hS σ C k (OAI.CompletedGauss.primaryGenerator D.val) W U v ((Ideal.absNorm (Ideal.span {k.val}):ℝ)/(P/gramIdealNorm C)) (Y/(gramIdealNorm C*gramIdealNorm D)))‖≤ K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Q/Y)* (Ideal.absNorm (jointFixedModulus S hS):ℝ)^ε*P^(1/6:ℝ) by
      have hb : 0≤b := (by linarith)
      obtain ⟨H₀,K,hK,hfreq⟩ := canonical_exceptional_frequency_sum a b M₀ ε ha hb hM₀ hε
      obtain ⟨L,hL,hideal⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ (F G : Finset SupportedIdeal), ∑ I ∈ F, ∑ J ∈ G, gramIdealNorm I^(-7/6+ε:ℝ)*gramIdealNorm J^(-2:ℝ) ≤ K by
          obtain ⟨C,hC,hb⟩ := supportedIdeal_rpow_finite_bound (-7/6+ε) (by linarith)
          obtain ⟨D,hD,hd⟩ := supportedIdeal_rpow_finite_bound (-2) (by norm_num)
          refine ⟨C*D, by positivity, ?_⟩
          intro F G
          rw [← Finset.sum_mul_sum]
          exact mul_le_mul (hb F) (hd G)
            (Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (gramIdealNorm_pos J).le _)) hC.le
      refine ⟨H₀,K*L,mul_pos hK hL,?_⟩
      intro W hcompact hs hW S hS σ F G E α hα hE U v P Y Q hP hY hQ
      let M : ℝ := Ideal.absNorm (jointFixedModulus S hS)
      let V := fun C D=>∑k∈E C D,
        canonicalLatticeBlock S hS σ C k (OAI.CompletedGauss.primaryGenerator D.val) W U v
          (Ideal.absNorm (Ideal.span {k.val}) /(P/gramIdealNorm C)) (Y/(gramIdealNorm C*gramIdealNorm D))
      let B := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Q/Y)*M^ε*P^(1/6:ℝ)
      have ht (C D : SupportedIdeal) (hC : C∈F) (hD : D∈G) :
          Q/Y^3 *‖V C D‖≤B*(gramIdealNorm C^(-7/6+ε)*gramIdealNorm D^(-2:ℝ)) := by
        have hc := gramIdealNorm_pos C
        have hd := gramIdealNorm_pos D
        apply (mul_le_mul_of_nonneg_left (hfreq W hcompact hs hW U S hS σ C (E C D) (hE C hC D hD) (OAI.CompletedGauss.primaryGenerator D.val) v
                  (P/gramIdealNorm C) (Y/(gramIdealNorm C*gramIdealNorm D)) (by positivity) (by positivity)) (show 0≤Q/Y^3 by positivity)).trans_eq
        change Q/Y^3 *(K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*
          gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(M*gramIdealNorm C)^ε*(P/gramIdealNorm C)^(1/6:ℝ))=_
        calc
          _= K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U *
            (Q/Y^3 *gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(M*gramIdealNorm C)^ε*(P/gramIdealNorm C)^(1/6:ℝ)) := by ring
          _=_ := by rw [show Q/Y^3 *gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2* (M*gramIdealNorm C)^ε*(P/gramIdealNorm C)^(1/6:ℝ)= Q/Y *M^ε*P^(1/6:ℝ)*(gramIdealNorm C^(-7/6+ε:ℝ)*gramIdealNorm D^(-2:ℝ)) by
              have hF : 0<M := (by
                    dsimp [M]
                    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (jointFixedModulus_nonzero S hS)))
              have hc := (gramIdealNorm_pos C)
              rw [Real.mul_rpow hF.le hc.le,Real.div_rpow hP.le hc.le,
                show -7/6+ε =ε+ -1 + -(1/6) by ring,
                Real.rpow_add hc,Real.rpow_add hc,Real.rpow_neg_one,
                Real.rpow_neg hc.le,Real.rpow_neg (gramIdealNorm_pos D).le,Real.rpow_two]
              field_simp];ring
      calc
        _≤_ := normalized_double_sum_bound F G α V hα _ (by positivity)
        _≤_ :=
          Finset.sum_le_sum (fun C hC=>Finset.sum_le_sum (fun D hD=>ht C D hC hD))
        _=B* ∑C∈F,∑D∈G,gramIdealNorm C^(-7/6+ε)*gramIdealNorm D^(-2:ℝ) := by simp only [Finset.mul_sum]
        _≤_ := mul_le_mul_of_nonneg_left (hideal F G) (by positivity)
        _=_ := by ring
  refine ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,?_⟩
  intro S hS hbad σ F E U v Y Q hY hQ
  let G:=sourceDivisorUnion F W hcompact Y hY
  have hα := fun C (_ : C∈F) D (_ : D∈G)=>show ‖sourceMobiusWeight W hcompact Y hY C D‖≤1 by
      unfold sourceMobiusWeight
      split_ifs
      · exact CubicEisenstein.norm_ideal_moebius_le_one _
      · simp
  rw [show sourceTruncation S hS σ F E W hcompact Y Q hY U v=sourceCanonicalSum S hS σ F (fun _=>E) W hcompact Y Q hY U v by
      unfold sourceTruncation sourceCanonicalSum
      congr 1
      apply Finset.sum_congr rfl
      intro C hC
      simp_rw [originalCommonBlock_eq_rectangle S hS hbad σ F C hC _ W hcompact Y Q hY hQ U v]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun D hD=>(Finset.mul_sum ..).symm),sourceCanonicalSum_split]
  exact (norm_add_le _ _).trans ((add_le_add (hbadbound W hcompact hs hWM S hS σ F G (fun C _=>exceptionalFrequencies S hS E C)
        _ hα
        (by intro C hC D hD k hk;exact (Finset.mem_filter.mp hk).2)
        U v (Y^2/Q) Y Q (by positivity) hY hQ.le) (hgood S hS σ F G (fun C _=>nonexceptionalFrequencies S hS E C)
              _ hα
              (by intro C hC D hD k hk;exact (Finset.mem_filter.mp hk).2)
              U v (Y^2/Q) Y Q (by positivity) hY hQ.le)).trans_eq (add_comm _ _))
