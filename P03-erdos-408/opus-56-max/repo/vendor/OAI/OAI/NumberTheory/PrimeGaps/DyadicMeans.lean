module

public import OAI.NumberTheory.PrimeGaps.VaughanBounds

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set

open scoped Classical

theorem primitiveCharacterMean_sum {ι } (Q) (s)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    primitiveCharacterMean Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,primitiveCharacterMean Q (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [primitiveCharacterMean]
  | cons a s ha ih =>
    simp only [Finset.sum_cons,primitiveCharacterMean_add,ih]

theorem vaughan_typeII_active_dyadic {q : ℕ} (X U V k) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈(Finset.range k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
        hyperbolaBlock X (2^j) (2^(j+1))
          (fun m=>if V < m then ArithmeticFunction.moebius m else 0)
          (fun n=>(vaughanSecondCoefficient U n)) χ := by
  rw [vaughan_typeII_dyadic X U V k hk]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hj'
  have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j) := by
    grind
  by_cases hl:V+1 < 2^(j+1)
  · exact show hyperbolaBlock X (2 ^ j) (2 ^ (j + 1)) (fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0) (fun n=>(vaughanSecondCoefficient U n:ℂ)) χ=0 by
      have hD : 0 < 2 ^ j := (pow_pos (by omega) _)
      have hU : X/ 2 ^ j ≤ U := (by omega)
      apply Finset.sum_eq_zero
      intro m hm
      have hnU:X/m ≤ U:=(Nat.div_le_div_left (by grind) hD).trans hU
      have hz: ∑ n∈Finset.range (X/m+1), vaughanSecondCoefficient U n *χ n =0 := by
        apply Finset.sum_eq_zero
        intro n hn
        simp [show vaughanSecondCoefficient U n=0 by
            rw [vaughanSecondCoefficient_eq]
            apply Finset.sum_eq_zero
            intro d hd
            have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
              (Nat.mem_divisors.mp hd).1
            grind]
      grind
  · apply Finset.sum_eq_zero
    grind

theorem sqrt_add_le_sqrt_add_sqrt {a b } (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sqrt_nonneg a,Real.sqrt_nonneg b]

theorem sqrt_product_le_twice {a b x } (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hab : a*b ≤ 4*x) :
    Real.sqrt a*Real.sqrt b ≤ 2*Real.sqrt x := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  grind

theorem sqrt_bilinear_hyperbolic_bound {m n x t z }
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
    (hmn : m*n ≤ 4*x) (hmt : m*t ≤ 4*x) (hnt : n*t ≤ 4*x) :
    Real.sqrt (m+z)*Real.sqrt (n+z) *Real.sqrt m*Real.sqrt n ≤
      4*x+Real.sqrt z*(8*x/Real.sqrt t)+z*(2*Real.sqrt x) := by
  have hmn' := sqrt_product_le_twice hm hn hx hmn
  have hmt' := sqrt_product_le_twice hm ht.le hx hmt
  have hnt' := sqrt_product_le_twice hn ht.le hx hnt
  have hcross : (m*Real.sqrt n+n*Real.sqrt m)*Real.sqrt t ≤ 8*x := by
    calc
      _ = Real.sqrt m*Real.sqrt n *
          (Real.sqrt m*Real.sqrt t+Real.sqrt n*Real.sqrt t) := by
        grind
      _ ≤ 2*Real.sqrt x *(4*Real.sqrt x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by grind
  apply (show Real.sqrt (m+z)*Real.sqrt (n+z) *Real.sqrt m*Real.sqrt n ≤ m*n+Real.sqrt z*(m*Real.sqrt n+n*Real.sqrt m)+z*Real.sqrt m*Real.sqrt n by
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
                (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = Real.sqrt m ^2* Real.sqrt n ^2+
            Real.sqrt z*(Real.sqrt m ^2*Real.sqrt n+ Real.sqrt n ^2*Real.sqrt m)+
            Real.sqrt z ^2*Real.sqrt m*Real.sqrt n := by ring
        _ = _ := by grind).trans
  simpa only [mul_assoc] using
    add_le_add (add_le_add hmn (mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross) (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left hmn' hz)

noncomputable def vaughanBilinearBound (Q X T : ℕ)  :=
  let z:ℝ:= Q ^2* harmonic (Q^2)
  4* X +Real.sqrt z*(8* X /Real.sqrt (T+1:ℕ))+z*(2*Real.sqrt X)

theorem harmonic_real_nonneg (n) : 0 ≤ (harmonic n:ℝ) := by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le

theorem vaughanBilinearBound_nonneg (Q X T) : 0 ≤ vaughanBilinearBound Q X T := by
  have hh:=harmonic_real_nonneg (Q^2)
  unfold vaughanBilinearBound
  positivity

theorem primitiveCharacterMean_mono_primitive {Q }
    {f g }
    (h : ∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
    primitiveCharacterMean Q f ≤ primitiveCharacterMean Q g := by
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  grind

theorem primitiveCharacterMean_constant_le (Q) {A } (hA : 0 ≤ A) :
    primitiveCharacterMean Q (fun _ _=>A) ≤ Q ^2*A := by
  classical
  calc
    _ ≤ ∑ _q:Fin Q,Q*A := by
      apply Finset.sum_le_sum
      intro q _
      let d:=q.val+1
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < d.totient:=by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hcard:Fintype.card (DirichletCharacter ℂ d)=d.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient := by
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by grind)
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ Q*A := mul_le_mul_of_nonneg_right (by exact_mod_cast show d ≤ Q by omega) hA
    _ = _ := by simp; ring

noncomputable def vaughanShortBound (Q X T : ℕ)  :=
  let K:=Real.sqrt Q*(1+Real.log Q)
  T *Real.log T+ T *(2*Real.log (X+1:ℕ)*K)+
    (T*T:ℕ)*Real.log (T*T:ℕ) *K

theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n:ℝ) := by
  positivity

theorem vaughanShortBound_nonneg (Q X T) : 0 ≤ vaughanShortBound Q X T := by
  unfold vaughanShortBound
  positivity

section
variable {q Q : ℕ}

theorem polya_constant_le (hqQ : q ≤ Q) :
    Real.sqrt q* harmonic q ≤ Real.sqrt Q*(1+Real.log Q) := by
  apply mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (log_nat_monotone hqQ)))
    (harmonic_real_nonneg _) (Real.sqrt_nonneg _)

theorem primitive_vaughan_bound_uniform (hq : 1 < q) (hqQ : q ≤ Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ ≤
      vaughanShortBound Q X T+
      ‖arithmeticCharacterSum X
        ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
          vaughanSecondCoefficient T) χ‖ := by
  rw [vaughan_typeII_exact]
  apply (show ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ ≤ (T:ℝ)*Real.log T+ (T:ℝ)*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ)))+ (T*T:ℕ)*Real.log (T*T:ℕ) *(Real.sqrt q*(harmonic q:ℝ))+ ‖triangularCharacterSum (vaughanFirstSequence T (X+1)) (vaughanSecondSequence T (X+1)) (fun m=>X/m.val+1) χ‖ by
      have hH : 0 ≤ harmonic q := by exact_mod_cast (harmonic_pos (by omega)).le
      rw [vaughan_character_identity,vaughan_typeII_exact]
      apply le_trans (norm_add_le _ _)
      apply add_le_add _ le_rfl
      apply le_trans (norm_sub_le _ _)
      apply add_le_add _ ((show ‖arithmeticCharacterSum X (OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.arithmeticCutoff T ArithmeticFunction.vonMangoldt *(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) χ‖ ≤ arithmeticL1 X (OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.arithmeticCutoff T ArithmeticFunction.vonMangoldt)*(Real.sqrt q*(harmonic q:ℝ)) by
          rw [arithmeticCharacterSum_convolution]
          have he (d : ℕ) : ∑ n∈Finset.Icc 1 (X/d),
              (ArithmeticFunction.zeta:ArithmeticFunction ℝ) n *χ (n:ZMod q) =
              ∑ n∈Finset.range (X/d+1),χ (n:ZMod q) := by
            trans ∑ n∈Finset.Icc 1 (X/d),χ (n:ZMod q)
            · apply Finset.sum_congr rfl
              intro n hn
              have hn0:n≠0:=by grind
              simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
            · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
          simp only [he]
          simpa only [arithmeticL1,Complex.norm_real,Real.norm_eq_abs] using primitive_typeI_bound hq hχ X X (fun d=>((OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.arithmeticCutoff T ArithmeticFunction.vonMangoldt) d))).trans
              (mul_le_mul_of_nonneg_right (by
                  let f:=arithmeticCutoff T ArithmeticFunction.moebius*
                    arithmeticCutoff T ArithmeticFunction.vonMangoldt
                  change arithmeticL1 X f ≤ _
                  rw [←show arithmeticCutoff (T*T) f=f by grind [arithmeticCutoff_eq_of_support, arithmeticCutoff_mul_support]]
                  apply arithmeticL1_cutoff_le
                  · positivity
                  · intro n hn
                    exact (show |(arithmeticCutoff T (ArithmeticFunction.moebius:ArithmeticFunction ℝ)* arithmeticCutoff T ArithmeticFunction.vonMangoldt) n| ≤ Real.log n by
                        rw [ArithmeticFunction.mul_apply]
                        calc
                          _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
                          _ ≤ ∑ p∈n.divisorsAntidiagonal,ArithmeticFunction.vonMangoldt p.2 := by
                            apply Finset.sum_le_sum
                            intro p _
                            rw [abs_mul]
                            exact (mul_le_mul (by
                                rw [arithmeticCutoff_apply]
                                split_ifs
                                · rw [ArithmeticFunction.intCoe_apply]
                                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=p.1)
                                · simp) (by
                                    rw [arithmeticCutoff_apply]
                                    split_ifs
                                    · exact (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
                                    · simp) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                          _ = _ := by
                            rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>ArithmeticFunction.vonMangoldt d),
                              ArithmeticFunction.vonMangoldt_sum]).trans (log_nat_monotone (Finset.mem_Icc.mp hn).2)) (by positivity)))
      exact (norm_add_le _ _).trans (add_le_add ((show ‖arithmeticCharacterSum X (OAI.LargePrimeGaps.arithmeticCutoff T ArithmeticFunction.vonMangoldt) χ‖ ≤ arithmeticL1 X (OAI.LargePrimeGaps.arithmeticCutoff T ArithmeticFunction.vonMangoldt) by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
            (by
                apply arithmeticL1_cutoff_le
                · positivity
                · intro n hn
                  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                  exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (Finset.mem_Icc.mp hn).2))) ((show ‖arithmeticCharacterSum X (OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius *ArithmeticFunction.log) χ‖ ≤ arithmeticL1 X (OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius)*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))) by
                rw [arithmeticCharacterSum_convolution]
                have he (d : ℕ) : ∑ n∈Finset.Icc 1 (X/d),
                    (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q) =
                    ∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q) := by
                  exact sum_Icc_one_eq_range_of_zero _ (by simp) _
                simp only [he]
                simpa only [arithmeticL1,Complex.norm_real,Real.norm_eq_abs] using primitive_typeI_log_bound hq hχ X X (fun d=>((OAI.LargePrimeGaps.arithmeticCutoff T ↑ArithmeticFunction.moebius) d))).trans
              (mul_le_mul_of_nonneg_right (by
                  have h:=arithmeticL1_cutoff_le X T ArithmeticFunction.moebius
                    zero_le_one (fun n _=>by
                      rw [ArithmeticFunction.intCoe_apply]
                      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))
                  linarith) (by positivity))))).trans
  apply add_le_add_left
  unfold vaughanShortBound
  apply add_le_add
  · apply add_le_add_right
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (polya_constant_le hqQ)
      (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))

end

theorem primeCharacterPrefix_nat {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    primeCharacterPrefix (X:ℝ) χ=arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ := by
  simp only [primeCharacterPrefix,arithmeticCharacterSum,Nat.floor_natCast,show Finset.Ioc 0 X=Finset.Icc 1 X by grind,mul_comm]

theorem primitiveErrorMass_eq_vonMangoldt_sum (X : ℕ) {q } (hq : 1 < q) :
    primitiveErrorMass (X:ℝ) q=
      ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ := by
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [primeCharacterError,ite_eq_right (by
      have hχ := (Finset.mem_filter.mp hχ).2
      let : NeZero q:=⟨by omega⟩
      intro he
      rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hχ
      omega),
    sub_zero,primeCharacterPrefix_nat]

theorem sum_Icc_one_eq_sum_fin {A } [AddCommMonoid A] (F : ℕ→A) (Q) :
    ∑ d∈Finset.Icc 1 Q,F d =∑ q:Fin Q,F (q.val+1) := by
  classical
  apply Finset.sum_bij (fun d hd=>⟨d-1,by grind⟩)
  · simp
  · grind
  · intro q _
    refine ⟨q.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  grind

theorem conductor_interval_error_le_vaughan (Q X T k R : ℕ) (hR : 1 ≤ R)
    (hk : X+1 ≤ 2^k) :
    (R:ℝ)* ∑ d∈Finset.Ioc R Q,primitiveErrorMass (X:ℝ) d/(d.totient:ℝ) ≤
      (Q:ℝ)^2*vaughanShortBound Q X T+
        (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*Real.log (X+1:ℕ) := by
  rw [show ∑ d∈Finset.Ioc R Q,primitiveErrorMass (X:ℝ) d/d.totient = ∑ q:Fin Q,if R < q.val+1 then primitiveErrorMass (X:ℝ) (q.val+1)/ (q.val+1).totient else 0 by rw [←show (Finset.Icc 1 Q).filter (fun d=>R < d)=Finset.Ioc R Q by grind,Finset.sum_filter,sum_Icc_one_eq_sum_fin],Finset.mul_sum]
  apply le_trans (b:=primitiveCharacterMean Q (fun q χ=>if 1 < q.val+1 then
    ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ else 0))
  · apply Finset.sum_le_sum
    intro q _
    by_cases hq:R < q.val+1
    · have hq1:1 < q.val+1:=by omega
      simp only [ite_eq_left hq,ite_eq_left hq1]
      rw [←primitiveErrorMass_eq_vonMangoldt_sum X hq1]
      calc
        _ ≤ (q.val+1:ℕ)*(primitiveErrorMass (X:ℝ) (q.val+1)/ (q.val+1).totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq.le)
            (div_nonneg (primitiveErrorMass_nonneg _ _) (Nat.cast_nonneg _))
        _ = _ := by ring
    · simp only [ite_eq_right hq,mul_zero]
      positivity
  · have h:=primitiveCharacterMean_mono_primitive (Q:=Q)
      (f:=fun q χ=>if 1 < q.val+1 then ‖arithmeticCharacterSum X ArithmeticFunction.vonMangoldt χ‖ else 0)
      (g:=fun _ χ=>vaughanShortBound Q X T+
        ‖arithmeticCharacterSum X
          ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
            vaughanSecondCoefficient T) χ‖) (fun q χ hχ=>by
        by_cases hq:1 < q.val+1
        · grind [primitive_vaughan_bound_uniform]
        · rw [ite_eq_right hq]
          exact add_nonneg (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
    rw [primitiveCharacterMean_add] at h
    exact h.trans (add_le_add (primitiveCharacterMean_constant_le _ (vaughanShortBound_nonneg _ _ _))
      (by
          apply (show primitiveCharacterMean Q (fun _ χ=>‖arithmeticCharacterSum X ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)* vaughanSecondCoefficient T) χ‖) ≤ ∑ j∈(Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j), ((k:ℝ)+1)*sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)* Real.sqrt ((2^(j+1):ℕ):ℝ)* (Real.sqrt ((X/2^j+1:ℕ):ℝ)*Real.log ((X/2^j+1:ℕ):ℝ)) by
              have h:=primitiveCharacterMean_mono (Q:=Q)
                (f:=fun _ χ=>‖arithmeticCharacterSum X
                  ((ArithmeticFunction.moebius-arithmeticCutoff T ArithmeticFunction.moebius)*
                    vaughanSecondCoefficient T) χ‖)
                (g:=fun _ χ=>∑ j∈(Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),
                  ‖hyperbolaBlock X (2^j) (2^(j+1))
                    (fun m=>if T < m then ArithmeticFunction.moebius m else 0)
                    (fun n=>(vaughanSecondCoefficient T n)) χ‖) (fun _ χ=>by
                      rw [vaughan_typeII_active_dyadic X T T k hk]
                      exact norm_sum_le _ _)
              rw [primitiveCharacterMean_sum] at h
              apply h.trans
              apply Finset.sum_le_sum
              intro j _
              exact vaughan_hyperbolaBlock_mean Q X T T (2^j) (2^(j+1)) k
                (pow_pos (by omega) _) ((Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans hk)).trans
          let K:=(k+1)*vaughanBilinearBound Q X T*Real.log (X+1:ℕ)
          have hK : 0 ≤ K := mul_nonneg
            (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
              (Real.log_nonneg (by simp))
          apply le_trans (b:=∑ _j∈(Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
          · apply Finset.sum_le_sum
            intro j hj
            obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hj).2
            have hb:=show sieveBilinearConstant Q (2^(j+1)) (X/2^j+1)* Real.sqrt ((2^(j+1):ℕ):ℝ)*Real.sqrt ((X/2^j+1:ℕ):ℝ) ≤ vaughanBilinearBound Q X T by
                obtain ⟨hmn,hmt,hnt⟩:=show 2^(j+1) *(X/2^j+1) ≤ 4*X ∧ 2^(j+1) *(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X by
                    have hprod : (T+1)*2^j ≤ X := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
                    have hX : 2^j ≤ X := by nlinarith
                    have hdiv := Nat.div_mul_le_self X (2^j)
                    have hpow : 2^(j+1)=2*2^j := by omega
                    refine ⟨show 2^(j+1) *(X/2^j+1) ≤ 4*X by nlinarith,?_,?_⟩
                    · nlinarith
                    nlinarith
                apply sqrt_bilinear_hyperbolic_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                  (Nat.cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _))
                · exact_mod_cast hmn
                · exact_mod_cast hmt
                · exact_mod_cast hnt
            calc
              _ = _ := by ring
              _ ≤ K := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (log_nat_monotone (Nat.add_le_add_right (Nat.div_le_self _ _) 1)) (by positivity)
                (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))
          · rw [Finset.sum_const,nsmul_eq_mul]
            have hc : (((Finset.range k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k := by
              exact_mod_cast (Finset.card_filter_le (Finset.range k) _).trans_eq (Finset.card_range k)
            nlinarith))

theorem vaughanShortBound_mono {Q P } (hQP : Q ≤ P) (X T) :
    vaughanShortBound Q X T ≤ vaughanShortBound P X T := by
  have hK : Real.sqrt Q*(1+Real.log Q) ≤ Real.sqrt P*(1+Real.log P) :=
    mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hQP))
      (add_le_add le_rfl (log_nat_monotone hQP))
      (by positivity) (Real.sqrt_nonneg _)
  unfold vaughanShortBound
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK
      (mul_nonneg (by norm_num) (log_nat_nonneg _))) (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left hK (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _)))

variable (Q : ℕ)

noncomputable def conductorHarmonicBound  := 1+Real.log (Q^2:ℕ)

theorem conductorHarmonicBound_pos : 0 < conductorHarmonicBound Q := by
  unfold conductorHarmonicBound
  positivity

noncomputable def highConductorBlockBound (X T R k : ℕ)  :=
  2* Q *vaughanShortBound Q X T+
    k *(k +1)*Real.log (X+1:ℕ) *
      (4* X / R +16*Real.sqrt (conductorHarmonicBound Q)* X /Real.sqrt (T+1:ℕ)+
        4* Q *conductorHarmonicBound Q*Real.sqrt X)
