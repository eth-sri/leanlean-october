module

public import OAI.NumberTheory.DirichletL.Detector.GramWeightedFrequency
public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalTrivial
public import OAI.NumberTheory.DirichletL.Detector.GramFrequencySummation

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.ProbeGramCommon

open RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma gramFrequency_image_sum (E : Finset GramFrequency) (f : O→ℝ) :
    ∑k∈E.image Subtype.val,f k =∑k∈E,f k.val :=
  by simp

theorem canonical_nonexceptional_frequency_sum (A) (hA : 2<A) (a₀ b₀)
    (ha₀ : 0<a₀) (hab : a₀<b₀) :
    ∃(J : ℕ)(H₀ : Finset (ℕ×ℕ)),
      ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a₀ b₀)(_hW : ContDiff ℝ ∞ W),
      ∃K : ℝ,0<K ∧ ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(E : Finset GramFrequency),
      (∀k∈E,¬ExceptionalFrequency S hS C k)→
      ∀(d : O)(U : SchwartzMap ℝ ℂ)(v H N : ℝ),0<H→0<N→
        ‖∑k∈E,canonicalLatticeBlock S hS σ C k d W U v (Ideal.absNorm (Ideal.span {k.val}) /H) N‖≤
        K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*
          Ideal.absNorm C.val *N^2*H*
          min 1 ((Ideal.absNorm (jointFixedModulus S hS) *Ideal.absNorm C.val*H/N)^A) := by
  obtain ⟨J,H₀,hblock⟩ := show ∃(J : ℕ)(H₀ : Finset (ℕ×ℕ)), ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a₀ b₀)(_hW : ContDiff ℝ ∞ W), ∃K : ℝ,0<K ∧ ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing) (C : SupportedIdeal)(k : GramFrequency),¬ExceptionalFrequency S hS C k→ ∀(d : O)(U : SchwartzMap ℝ ℂ)(v H N : ℝ),0<H→0<N→ ‖canonicalLatticeBlock S hS σ C k d W U v ((Ideal.absNorm (Ideal.span {k.val}):ℝ)/H) N‖≤ K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J* (Ideal.absNorm C.val:ℝ)*N^2* min 1 (((Ideal.absNorm (jointFixedModulus S hS):ℝ)*Ideal.absNorm C.val*H/N)^A)* (1+(Ideal.absNorm (Ideal.span {k.val}):ℝ)/H)^(-2:ℝ) by
      obtain ⟨J,H₀,hblock⟩ := show ∃(J : ℕ)(H : Finset (ℕ×ℕ)), ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a₀ b₀)(_hW : ContDiff ℝ ∞ W), ∃K : ℝ,0<K ∧ ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing) (C : SupportedIdeal)(k : GramFrequency),¬ExceptionalFrequency S hS C k→ ∀(d : O)(U : SchwartzMap ℝ ℂ)(v T N : ℝ),0≤T→0<N→ ‖canonicalLatticeBlock S hS σ C k d W U v T N‖≤ K*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J/(1+T)^(A+2)* (Ideal.absNorm C.val:ℝ)*N^2* min 1 (((Ideal.absNorm (jointFixedModulus S hS):ℝ)*Ideal.absNorm C.val* Ideal.absNorm (Ideal.span {k.val})/N)^A) by
          obtain ⟨J,H,hsource⟩ := literal_nonexceptional_source A (A+2) hA a₀ b₀ ha₀ hab
          refine ⟨J,H,?_⟩
          intro W hs hW
          obtain ⟨K,hK,hsource⟩ := hsource W hs hW
          refine ⟨K,hK,?_⟩
          intro S hS σ C k hk d U v T N hT hN
          obtain ⟨p,hp,hout,he⟩ := nonexceptional_prime S hS C k hk
          let : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
          have hg := outside_exceptional_good S hS C p hp hout
          have hd := outside_exceptional_not_dvd S hS C p hp hout
          have hcspan := (OAI.CompletedGauss.primaryGenerator_spec _ (OAI.CanonicalQuadraticSieve.supported_primaryGenerator_ne_zero _ C.property)).1
          have hf : Ideal.span {OAI.CompletedGauss.primaryGenerator C.val}=∏i : GramPrime C,gramPrime C i^gramExponent C i := hcspan.trans (gramPrime_product C)
          simpa only [canonicalLatticeBlock,canonicalJoint,hcspan] using (hsource S hS σ (OAI.CompletedGauss.primaryGenerator C.val) k.val
                (OAI.CanonicalQuadraticSieve.supported_primaryGenerator_ne_zero _ C.property) k.property
                (gramNumeratorData k).unit (gramNumeratorData k).lambdaExponent (gramNumeratorData k).twoExponent
                (gramNumeratorData k).good (gramNumeratorData k).supported (gramNumeratorData k).factor
                (gramPrime C) (gramPrime_good C) (gramExponent C) (gramExponent_pos C) hf
                p hp.ne_zero hg.1 hg.2 hd.1 hd.2 he U v T hT d N hN).2
      refine ⟨J,H₀,?_⟩
      intro W hs hW
      obtain ⟨K,hK,hblock⟩ := hblock W hs hW
      refine ⟨K,hK,?_⟩
      intro S hS σ C k hk d U v H N hH hN
      let t : ℝ := Ideal.absNorm (Ideal.span {k.val}) /H
      let L : ℝ := Ideal.absNorm (jointFixedModulus S hS) *Ideal.absNorm C.val*H/N
      have ht : 0≤t := by positivity
      have hb := hblock S hS σ C k hk d U v t N ht hN
      rw [show (Ideal.absNorm (jointFixedModulus S hS):ℝ)*Ideal.absNorm C.val*Ideal.absNorm (Ideal.span {k.val})/N=L*t by
          dsimp [L,t]
          field_simp] at hb
      apply hb.trans
      calc
        _≤_ :=
          mul_le_mul_of_nonneg_left (show min 1 ((L*t)^A)≤(1+t)^A*min 1 (L^A) by
              by_cases h : L^A≤1
              · rw [min_eq_right h]
                apply (min_le_right _ _).trans
                rw [mul_pow,mul_comm]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (by linarith) _) (pow_nonneg (by positivity) _)
              · rw [min_eq_left (le_of_not_ge h),mul_one]
                exact (min_le_left _ _).trans (one_le_pow₀ (by linarith))) (by positivity)
        _=K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J* Ideal.absNorm C.val *N^2*
            min 1 (L^A)*(1+t)^(-2:ℝ) := by
          rw [Real.rpow_neg (show 0<1+t by linarith).le,Real.rpow_two,pow_add]
          field_simp
        _=_ := rfl
  obtain ⟨L,hL,hcount⟩ := show ∃ K : ℝ, 0<K ∧ ∀ (E : Finset O) (H : ℝ), 0<H → (∀ k∈E,k≠0) → ∑ k∈E,(1+OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm k/H)^(-2:ℝ) ≤ K*H by
      refine ⟨512,by norm_num,?_⟩
      intro E H hH hE
      have hh := OAI.SevenEighths.ProbeGramFrequencySummation.finite_weighted_of_count E OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm_nonneg
        128 1 H (by norm_num) (by norm_num) hH (by
          intro F hFE R hR hN
          simpa only [Real.rpow_one] using
            by
                by_cases hr : 1≤R
                · apply DescentFiberCost.finite_element_count_real F R hr
                  intro k hk
                  simpa only [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm]
                    using hN k hk
                · rw [show F=∅ by grind [OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm_one_le],Finset.card_empty,Nat.cast_zero]
                  positivity)
      norm_num only [Real.rpow_one,show 4*128=512 by norm_num] at hh
      exact hh
  refine ⟨J,H₀,?_⟩
  intro W hs hW
  obtain ⟨K,hK,hblock⟩ := hblock W hs hW
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro S hS σ C E hE d U v H N hH hN
  have hc := hcount (E.image Subtype.val) H hH (by
    intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact j.property)
  rw [gramFrequency_image_sum] at hc
  let V := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J* Ideal.absNorm C.val *N^2*
    min 1 ((Ideal.absNorm (jointFixedModulus S hS) *Ideal.absNorm C.val*H/N)^A)
  calc
    _≤_ := norm_sum_le _ _
    _≤_ :=
      Finset.sum_le_sum (fun k hk=>hblock S hS σ C k (hE k hk) d U v H N hH hN)
    _=_ := (Finset.mul_sum ..).symm
    _≤_ := mul_le_mul_of_nonneg_left hc (by positivity)
    _=_ := by ring

theorem canonical_exceptional_frequency_sum (a b M ε : ℝ) (ha : 0<a) (hb : 0≤b)
    (hM : 0≤M) (hε : 0<ε) :
    ∃H₀ : Finset (ℕ×ℕ),∃K : ℝ,0<K ∧
      ∀(W : ℝ→ℂ)(_hcompact : HasCompactSupport W),
      Function.support W⊆Set.Icc a b →(∀x,‖W x‖≤M)→
      ∀(U : SchwartzMap ℝ ℂ)(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(E : Finset GramFrequency),
      (∀k∈E,ExceptionalFrequency S hS C k)→
      ∀(d : O)(v H N : ℝ),0<H→0<N→
        ‖∑k∈E,canonicalLatticeBlock S hS σ C k d W U v (Ideal.absNorm (Ideal.span {k.val}) /H) N‖≤
        K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U* Ideal.absNorm C.val *N^2*
          (Ideal.absNorm (jointFixedModulus S hS) *Ideal.absNorm C.val)^ε*H^(1/6:ℝ) := by
  obtain ⟨H₀,K,hK,hblock⟩ := show ∃s : Finset (ℕ×ℕ),∃K : ℝ,0<K ∧ ∀(W : ℝ→ℂ)(_hcompact : HasCompactSupport W), Function.support W⊆Set.Icc a b →(∀x,‖W x‖≤M)→ ∀(U : SchwartzMap ℝ ℂ)(S : Finset Id)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing) (C : SupportedIdeal)(k : GramFrequency)(d : O)(N T v : ℝ),0<N→0≤T→ (1+T)^2*‖canonicalLatticeBlock S hS σ C k d W U v T N‖≤ K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Ideal.absNorm C.val:ℝ)*N^2 by
      obtain ⟨s,K,hK,hprofile⟩ := shellProfile_weighted_bound a b M ha hM 2
      refine ⟨s,(1+128*b)^2*K,by positivity,?_⟩
      intro W hcompact hs hW U S hS σ C k d N T v hN hT
      let F:=shellLatticeColumns W hcompact N hN
      let G:=F
      have hF0 : ∀z∈F,z≠0 := by
          intro n hn
          intro hz
          have hh := (hs ((shellLatticeColumns_mem W hcompact N hN n).mp hn)).1
          simp only [hz,map_zero,norm_zero,zero_pow (by decide : 2≠0),zero_div] at hh
          linarith
      have hG0 : ∀z∈G,z≠0 := hF0
      have hFN : ∀z∈F,‖OAI.ConcreteTraceCRT.eisEmbedding z‖^2≤b*N := fun n hn => (div_le_iff₀ hN).mp (hs ((shellLatticeColumns_mem W hcompact N hN n).mp hn)).2
      have hGN : ∀z∈G,‖OAI.ConcreteTraceCRT.eisEmbedding z‖^2≤b*N := hFN
      unfold canonicalLatticeBlock
      rw [show ∑'m : O×O,(fun n m=>canonicalJoint S hS σ C k (d*n) (d*m)) m.1 m.2*shellProfile W v U T (‖OAI.ConcreteTraceCRT.eisEmbedding m.1‖^2/N) (‖OAI.ConcreteTraceCRT.eisEmbedding m.2‖^2/N) = ∑n∈shellLatticeColumns W hcompact N hN,∑m∈shellLatticeColumns W hcompact N hN, (fun n m=>canonicalJoint S hS σ C k (d*n) (d*m)) n m*shellProfile W v U T (‖OAI.ConcreteTraceCRT.eisEmbedding n‖^2/N) (‖OAI.ConcreteTraceCRT.eisEmbedding m‖^2/N) by
          rw [tsum_eq_sum (s:= shellLatticeColumns W hcompact N hN ×ˢ shellLatticeColumns W hcompact N hN) (by
            grind [shell_lattice_support])]
          exact Finset.sum_product _ _ _]
      have hcoef (n m : O) : ‖canonicalJoint S hS σ C k (d*n) (d*m)‖≤(Ideal.absNorm C.val:ℝ) :=
        canonicalJoint_norm S hS σ C k _ _
      have hpoint (n m : O) : (1+T)^2*‖canonicalJoint S hS σ C k (d*n) (d*m)*
          shellProfile W v U T (‖OAI.ConcreteTraceCRT.eisEmbedding n‖^2/N) (‖OAI.ConcreteTraceCRT.eisEmbedding m‖^2/N)‖≤
          (Ideal.absNorm C.val:ℝ)*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U) := by
        rw [norm_mul]
        calc
          _ = ‖canonicalJoint S hS σ C k (d*n) (d*m)‖*
              ((1+T)^2*‖shellProfile W v U T (‖OAI.ConcreteTraceCRT.eisEmbedding n‖^2/N) (‖OAI.ConcreteTraceCRT.eisEmbedding m‖^2/N)‖) := by ring
          _ ≤ _ := mul_le_mul (hcoef n m) (hprofile W hs hW U v T _ _ hT) (by positivity) (by positivity)
      calc
        _ ≤ (1+T)^2* ∑n∈F,∑m∈G,‖canonicalJoint S hS σ C k (d*n) (d*m)*
            shellProfile W v U T (‖OAI.ConcreteTraceCRT.eisEmbedding n‖^2/N) (‖OAI.ConcreteTraceCRT.eisEmbedding m‖^2/N)‖ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _=>norm_sum_le _ _)
        _ ≤ F.card*G.card*((Ideal.absNorm C.val:ℝ)*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) := by
          simp_rw [Finset.mul_sum]
          calc
            _ ≤ ∑n∈F,∑m∈G,(Ideal.absNorm C.val:ℝ)*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U) :=
              Finset.sum_le_sum (fun n _=>Finset.sum_le_sum (fun m _=>hpoint n m))
            _ = _ := by simp;ring
        _ ≤ (128*b)^2*N^2 *((Ideal.absNorm C.val:ℝ)*(K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Finset.card_product,Nat.cast_mul] using show ((F×ˢG).card:ℝ)≤(128*b)^2*N^2 by
              have hN := hN.le
              rw [Finset.card_product,Nat.cast_mul]
              nlinarith [annular_element_count F b N hb hN hF0 hFN, annular_element_count G b N hb hN hG0 hGN]
        _ ≤ _ := by
          have hb' : (128*b)^2≤(1+128*b)^2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hb' (show 0≤N^2*((Ideal.absNorm C.val:ℝ)*
            (K*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)) by positivity)]
  obtain ⟨L,hL,hcount⟩ := show ∃ K : ℝ, 0<K ∧ ∀ G : Ideal O, G≠0 → ∀ (E : Finset O) (H : ℝ), 0<H → (∀ k∈E,k≠0) → (∀ k∈E,∀ P∉IdealMobiusDivisorSum.primeSupport G, CenteredExceptionalCount.valuation (Ideal.span {k}) P % 6=0) → ∑ k∈E,(1+OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm k/H)^(-2:ℝ) ≤ K*(Ideal.absNorm G:ℝ)^ε*H^(1/6:ℝ) by
      obtain ⟨C,hC,hcount⟩ := ProbePhysical.lowGramExceptional_count ε hε
      refine ⟨4*C,by positivity,?_⟩
      intro G hG E H hH hE hres
      have hh := OAI.SevenEighths.ProbeGramFrequencySummation.finite_weighted_of_count E OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm OAI.SevenEighths.ProbeGramFrequencySummation.frequencyNorm_nonneg
        (C*(Ideal.absNorm G:ℝ)^ε) (1/6) H (by positivity) (by norm_num) hH (by
          intro F hFE R hR hN
          exact hcount G hG F R hR.le (fun k hk=>hE k (hFE hk))
            (fun k hk=>hres k (hFE hk)) hN)
      linarith
  refine ⟨H₀,K*L,mul_pos hK hL,?_⟩
  intro W hcompact hs hW U S hS σ C E hE d v H N hH hN
  have hc := hcount (exceptionalModulus S hS C) (exceptionalModulus_nonzero S hS C)
    (E.image Subtype.val) H hH
    (by intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact j.property)
    (by intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact hE j hj)
  rw [gramFrequency_image_sum,exceptionalModulus_norm,Nat.cast_mul] at hc
  let V := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U* Ideal.absNorm C.val *N^2
  have hp (k : GramFrequency) :
      ‖canonicalLatticeBlock S hS σ C k d W U v ((Ideal.absNorm (Ideal.span {k.val}):ℝ)/H) N‖≤
        V*(1+(Ideal.absNorm (Ideal.span {k.val}):ℝ)/H)^(-2:ℝ) := by
    have hpos : 0<1+(Ideal.absNorm (Ideal.span {k.val}):ℝ)/H := by positivity
    rw [Real.rpow_neg hpos.le,Real.rpow_two,←div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    convert hblock W hcompact hs hW U S hS σ C k d N _ v hN (show 0≤(Ideal.absNorm (Ideal.span {k.val}):ℝ)/H by positivity) using 1 ; ring
  calc
    _≤_ := norm_sum_le _ _
    _≤_ := Finset.sum_le_sum (fun k _=>hp k)
    _=_ := (Finset.mul_sum ..).symm
    _≤_ := mul_le_mul_of_nonneg_left hc (by positivity)
    _=_ := by ring
