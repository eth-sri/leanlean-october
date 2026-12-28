module

public import OAI.NumberTheory.PrimeGaps.VaughanIdentity

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set

open scoped Classical

theorem sequenceSize_le_of_norm_le {N : ℕ} (a : Fin N→ℂ) {A }
    (hA : 0 ≤ A) (ha : ∀ n,‖a n‖ ≤ A) : sequenceSize a ≤ Real.sqrt N*A := by
  have hh : sequenceSize a^2 ≤ N*A^2 := by
    rw [sequenceSize_sq]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : Real.sqrt N ^2=N := by simp
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
  grind

noncomputable def vaughanFirstSequence (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V < m.val then ArithmeticFunction.moebius m.val else 0

noncomputable def vaughanSecondSequence (U N : ℕ) : Fin N→ℂ :=
  fun n=>(vaughanSecondCoefficient U n.val)

section
variable {E : Type*} [AddCommMonoid E] (F : ℕ→E)

theorem sum_Icc_one_eq_range_of_zero (hF : F 0=0) (N) :
    ∑ n∈Finset.Icc 1 N,F n =∑ n∈Finset.range (N+1),F n := by
  apply Finset.sum_subset
  · grind
  grind

theorem sum_range_filter_prefix {N K } (hK : K ≤ N) :
    (∑ n∈Finset.range (N+1),if n<K+1 then F n else 0)=
      ∑ n∈Finset.range (K+1),F n := by
  rw [←Finset.sum_filter]
  congr 1
  grind

end

section
variable {q : ℕ} (X : ℕ)

theorem arithmeticCharacterSum_convolution_triangular
    (f g) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      triangularCharacterSum (fun m:Fin (X+1)=>(f m.val))
        (fun n:Fin (X+1)=>(g n.val)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution, sum_Icc_one_eq_range_of_zero _ (by simp), show triangularCharacterSum (fun m=>(f m.val)) (fun n=>(g n.val)) (fun m=>X/m.val+1) χ= ∑ m∈Finset.range (X+1),∑ n∈Finset.range (X+1), if n<X/m+1 then f m * g n *χ _*χ _ else 0 by
      unfold triangularCharacterSum
      trans ∑ m:Fin (X+1),∑ n∈Finset.range (X+1),
        if n<X/m.val+1 then f m.val * g n *χ m.val*χ n else 0
      · apply Finset.sum_congr rfl
        intro m _
        exact Fin.sum_univ_eq_sum_range (fun n=>
          if n<X/m.val+1 then f m.val * g n *χ _*χ n else 0) _
      · exact Fin.sum_univ_eq_sum_range (fun m=>∑ n∈Finset.range (X+1),
          if n<X/m+1 then f m * g n *χ m*χ n else 0) _]
  apply Finset.sum_congr rfl
  intro m _
  rw [sum_Icc_one_eq_range_of_zero _ (by simp), ←sum_range_filter_prefix _ (Nat.div_le_self X m)]
  rw [Finset.mul_sum]
  grind

theorem vaughan_typeII_exact (U V : ℕ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      triangularCharacterSum (vaughanFirstSequence V (X+1))
        (vaughanSecondSequence U (X+1)) (fun m=>X/m.val+1) χ := by
  rw [arithmeticCharacterSum_convolution_triangular]
  congr 1
  funext m
  change (((ArithmeticFunction.moebius m.val:ℝ)-
    if m.val ≤ V then (ArithmeticFunction.moebius m.val:ℝ) else 0 :ℝ):ℂ)=_
  by_cases hm:m.val ≤ V
  · simp [vaughanFirstSequence,hm,not_lt_of_ge hm]
  · simp [vaughanFirstSequence,hm,lt_of_not_ge hm]

end

noncomputable def arithmeticL1 (X) (f : ArithmeticFunction ℝ)  :=
  ∑ n∈Finset.Icc 1 X,|f n|

theorem arithmeticL1_cutoff_le (X D) (f) {A }
    (hA : 0 ≤ A) (hf : ∀ n∈Finset.Icc 1 D,|f n| ≤ A) :
    arithmeticL1 X (arithmeticCutoff D f) ≤ D *A := by
  rw [show arithmeticL1 X (arithmeticCutoff D f)= ∑ n∈(Finset.Icc 1 X).filter (fun n=>n ≤ D),|f n| by
      simp only [arithmeticL1,arithmeticCutoff_apply,Finset.sum_filter]
      grind]
  have hs : (Finset.Icc 1 X).filter (fun n=>n ≤ D) ⊆ Finset.Icc 1 D := by
    grind
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun n hn=>hf n (hs hn))
    _ = ((Finset.Icc 1 X).filter (fun n=>n ≤ D)).card *A := by simp
    _ ≤ D*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast by simpa using Finset.card_le_card hs

theorem arithmeticCutoff_mul_support (U V n) (f g)
    (hn : U*V < n) : (arithmeticCutoff U f*arithmeticCutoff V g) n=0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1:p.1 ≤ U
  · by_cases h2:p.2 ≤ V
    · have h:=Nat.mul_le_mul h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]

theorem arithmeticCutoff_eq_of_support (D) (f)
    (hf : ∀ n,D<n→f n=0) : arithmeticCutoff D f=f := by
  ext n
  by_cases hn:n ≤ D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]

section
variable {q : ℕ} (X D E : ℕ)

noncomputable def hyperbolaBlock
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q)  :=
  ∑ m∈Finset.Ico D E,a m*χ m *
    ∑ n∈Finset.range (X/m+1),b n*χ n

theorem hyperbolaBlock_eq_triangle (hD : 0 < D)
    (a b) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X D E a b χ=
      triangularCharacterSum (sequenceMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ := by
  classical
  rw [show triangularCharacterSum (sequenceMask (fun m=>D ≤ m.val) (fun m=>a m.val)) (fun n=>b n.val) (fun m=>X/m.val+1) χ= ∑ m∈Finset.range E,∑ n∈Finset.range (X/D+1), if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ _*χ _ else 0 by
      unfold triangularCharacterSum sequenceMask
      trans ∑ m:Fin E,∑ n∈Finset.range (X/D+1),
        if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ m.val*χ n else 0
      · apply Finset.sum_congr rfl
        intro m _
        by_cases hm:D ≤ m.val <;>
          simpa  using
            Fin.sum_univ_eq_sum_range (fun n=>
              if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ _*χ _ else 0) (X/D+1)
      · exact Fin.sum_univ_eq_sum_range (fun m=>∑ n∈Finset.range (X/D+1),
          if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ m*χ n else 0) _]
  unfold hyperbolaBlock
  rw [←show (Finset.range E).filter (fun m=>D ≤ m)=Finset.Ico D E by grind,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm:D ≤ m
  · rw [←sum_range_filter_prefix _ (Nat.div_le_div_left hm hD)]
    rw [Finset.mul_sum]
    grind
  · simp [hm]

end

theorem sum_Ico_one_pow_two {A } [AddCommMonoid A] (F : ℕ→A) (k) :
    ∑ m∈Finset.Ico 1 (2^k),F m =
      ∑ j∈Finset.range k,∑ m∈Finset.Ico (2^j) (2^(j+1)),F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih,Finset.sum_Ico_consecutive]
    · grind
    grind

theorem vaughan_hyperbolaBlock_mean (Q X U V D E k : ℕ) (hD : 0 < D)
    (hk : X/D+1 ≤ 2^k) :
    primitiveCharacterMean Q (fun _ χ=>‖hyperbolaBlock X D E
      (fun m=>if V < m then ArithmeticFunction.moebius m else 0)
      (fun n=>(vaughanSecondCoefficient U n)) χ‖) ≤
      (k +1)*sieveBilinearConstant Q E (X/D+1)*Real.sqrt E*
        (Real.sqrt (X/D+1:ℕ) *Real.log (X/D+1:ℕ)) := by
  have h:=by
      apply (show primitiveCharacterMean Q (fun _ χ=>‖triangularCharacterSum (sequenceMask (fun m=>D ≤ m.val) (vaughanFirstSequence V E)) (sequenceMask (fun _=>True) (vaughanSecondSequence U (X/D+1))) (fun m=>X/m.val+1) χ‖) ≤ ((k:ℝ)+1)*sieveBilinearConstant Q E (X/D+1)*sequenceSize (sequenceMask (fun m=>D ≤ m.val) (vaughanFirstSequence V E))*sequenceSize (sequenceMask (fun _=>True) (vaughanSecondSequence U (X/D+1))) by
          apply triangular_primitive_mean_dyadic Q E (X/D+1) k 0 (sequenceMask (fun m=>D ≤ m.val) (vaughanFirstSequence V E)) (sequenceMask (fun _=>True) (vaughanSecondSequence U (X/D+1))) (fun m=>X/m.val+1)
          grind).trans
      have hC : 0 ≤ (k+1)*sieveBilinearConstant Q E (X/D+1) :=
        mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _)
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          ((sequenceMask_size_le _ _).trans (by
              simpa  using sequenceSize_le_of_norm_le _
                zero_le_one (by
                    intro m
                    unfold vaughanFirstSequence
                    split_ifs
                    · rw [Complex.norm_intCast]
                      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=m.val)
                    · simp))) hC
      · exact (sequenceMask_size_le _ _).trans (by
          apply sequenceSize_le_of_norm_le _ _ (by
              intro n
              rw [vaughanSecondSequence,Complex.norm_real,Real.norm_eq_abs,
                abs_of_nonneg (by
                    rw [vaughanSecondCoefficient_eq]
                    positivity)]
              exact (show vaughanSecondCoefficient U (↑n)≤Real.log (↑n) by
                  rw [vaughanSecondCoefficient_eq,←ArithmeticFunction.vonMangoldt_sum]
                  apply Finset.sum_le_sum
                  intro d _
                  split_ifs
                  · rfl
                  · exact ArithmeticFunction.vonMangoldt_nonneg).trans (log_nat_monotone n.isLt.le))
          positivity)
      · exact sequenceSize_nonneg _
      positivity
  rw [show sequenceMask (fun _=>True) (vaughanSecondSequence U (X/D+1))=vaughanSecondSequence U (X/D+1) by
      funext n
      simp [sequenceMask]] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖hyperbolaBlock X D E
      (fun m=>if V < m then ArithmeticFunction.moebius m else 0)
      (fun n=>(vaughanSecondCoefficient U n)) χ‖)=
      fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖triangularCharacterSum
        (sequenceMask (fun m=>D ≤ m.val) (vaughanFirstSequence V E))
        (vaughanSecondSequence U (X/D+1)) (fun m=>X/m.val+1) χ‖ := by
    funext q χ
    rw [hyperbolaBlock_eq_triangle X D E hD]
    rfl
  grind

variable {q : ℕ} (X : ℕ)

theorem hyperbolaBlock_extend (E) (hE : X+1 ≤ E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ := by
  unfold hyperbolaBlock
  apply Finset.sum_subset
  · grind
  · intro m hm hm'
    simp [Nat.div_eq_of_lt (show X < m by grind),hb]

theorem arithmeticCharacterSum_convolution_dyadic (k)
    (hk : X+1 ≤ 2^k) (f g) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f*g) χ=
      ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>(f m)) (fun n=>(g n)) χ := by
  rw [arithmeticCharacterSum_convolution, show ∑ m∈Finset.Icc 1 X, f m *χ m* ∑ n∈Finset.Icc 1 (X/m), g n *χ n = hyperbolaBlock X 1 (X+1) (fun m=>(f m)) (fun n=>(g n)) χ by
      unfold hyperbolaBlock
      rw [show Finset.Ico 1 (X+1)=Finset.Icc 1 X by grind]
      apply Finset.sum_congr rfl
      intro m _
      rw [sum_Icc_one_eq_range_of_zero _ (by simp)],hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
  exact sum_Ico_one_pow_two _ k

theorem vaughan_typeII_dyadic (U V k) (hk : X+1 ≤ 2^k)
    (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X
      ((ArithmeticFunction.moebius-arithmeticCutoff V ArithmeticFunction.moebius)*
        vaughanSecondCoefficient U) χ=
      ∑ j∈Finset.range k,hyperbolaBlock X (2^j) (2^(j+1))
        (fun m=>if V < m then ArithmeticFunction.moebius m else 0)
        (fun n=>(vaughanSecondCoefficient U n)) χ := by
  rw [arithmeticCharacterSum_convolution_dyadic X k hk]
  have hf : (fun m=>((ArithmeticFunction.moebius-
        arithmeticCutoff V ArithmeticFunction.moebius :ArithmeticFunction ℝ) m:ℂ))=
      fun m=>if V < m then (ArithmeticFunction.moebius m:ℂ) else 0 := by
    funext m
    change ((ArithmeticFunction.moebius m -
      if m ≤ V then (ArithmeticFunction.moebius m:ℝ) else 0 :ℝ):ℂ)=_
    by_cases hm:m ≤ V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  grind
