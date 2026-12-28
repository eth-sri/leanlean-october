module

public import OAI.NumberTheory.DirichletL.Moments.ZeroMeanBridge
public import OAI.NumberTheory.DirichletL.Moments.SourceMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSupportedZeroEnergy

open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve IdealMobiusDivisorSum CenteredMomentAddedZeroUniform CenteredMomentSourceMass CenteredMomentZeroMode CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentFirstLocalization CenteredMomentZeroMeanBridge EisensteinSchwartzPoisson HeckeFamily

local notation "O" => ActualEisensteinCubic.O

section
variable (S : Finset (Ideal O))

theorem idealZeroEnergy_filter (hS : ∀ I∈S,Supported I)
    (c) (K) (p) [DecidablePred p]
    (hc : ∀ I∈S, ¬p I → c I=0) :
    idealZeroEnergy S hS c K =
      idealZeroEnergy (S.filter p) (fun I h => hS I (Finset.mem_filter.mp h).1) c K := by
  let e : S.filter p → S := fun I => ⟨I.val,(Finset.mem_filter.mp I.property).1⟩
  let ep : S.filter p × S.filter p → S × S := fun q => (e q.1,e q.2)
  have he : Function.Injective e := by
    intro I J h
    grind
  have hep : Function.Injective ep := by
    intro q r h
    grind
  let f : S × S → ℂ := fun q => c q.1.val * star (c q.2.val) *
    (((K / ‖eisEmbedding (idealColumn S q.1 * idealColumn S q.2)‖^2 : ℝ) : ℂ) *
      CenteredMomentRowNorm.pairFourier (idealColumn S q.1) (idealColumn S q.2)
        (idealColumn_supported S hS q.1) (idealColumn_supported S hS q.2) 0)
  have hs : Function.support f ⊆ Set.range ep := by
    intro q hq
    have hi : p q.1.val := by
      by_contra hn
      exact hq (by grind)
    have hj : p q.2.val := by
      by_contra hn
      exact hq (by grind)
    exact ⟨(⟨q.1.val,Finset.mem_filter.mpr ⟨q.1.property,hi⟩⟩,
      ⟨q.2.val,Finset.mem_filter.mpr ⟨q.2.property,hj⟩⟩),rfl⟩
  have ht := hep.tsum_eq hs
  simpa only [tsum_fintype,Fintype.sum_prod_type,f,ep,e,idealZeroEnergy,idealColumn] using ht.symm

section
variable (c : Ideal O → ℂ)

def activeColumns  :=
  (supportedColumns S).filter (fun I => c I≠0)

lemma activeColumns_supported
    (I) (hI : I∈activeColumns S c) : Supported I :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2

end

end

theorem zeroEnergy_eq_active_original (η) (m A) (t)
    (S) (c) (W) (K) :
    zeroEnergy η m A t S c W K =
      idealZeroEnergy (activeColumns S c) (activeColumns_supported S c)
        (fun I => c I*rowWeight η m A 1 t I) K * paperRadialFourier W 0 := by
  rw [zeroEnergy_eq_original]
  congr 1
  exact idealZeroEnergy_filter _ _
    _ K _
    (fun I _ h => by grind)

section
variable {ι : Type*} [Fintype ι] (S : Finset (Tuple ι)) (β : Tuple ι → ℂ)

theorem finiteColumnCoefficient_witness (I)
    (hI : finiteColumnCoefficient S β I≠0) :
    ∃ v∈S, β v≠0 ∧ finiteTupleProduct v=I := by
  obtain ⟨v,hv,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  grind

theorem finiteColumnCoefficient_norm_le (B) (hB : 0≤B)
    (hβ : ∀ v∈S, finiteTupleProduct v≠0 → ‖β v‖≤B) (I) (hI : I≠0) :
    ‖finiteColumnCoefficient S β I‖ ≤ B* (idealDivisors I).card ^(Fintype.card ι+2) := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _v∈S.filter (fun v => finiteTupleProduct v=I),B := by
      apply Finset.sum_le_sum
      grind
    _ = B* (S.filter (fun v => finiteTupleProduct v=I)).card := by simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact_mod_cast by
          let T := S.filter (fun v => finiteTupleProduct v=I)
          let f (v : T) : ι ⊕ Fin 2 → idealDivisors I := fun i => ⟨v.val i,by
            apply (mem_idealDivisors hI).mpr
            rw [← (Finset.mem_filter.mp v.property).2]
            exact Finset.dvd_prod_of_mem v.val (Finset.mem_univ i)⟩
          simpa 
            using Fintype.card_le_of_injective f (by
                intro v w he
                apply Subtype.ext
                funext i
                exact congrArg Subtype.val (congrFun he i))

end

theorem active_tuple_zero_energy_bound (N) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι≤N →
      ∀ (η : Character) (m A : O) (t : ℝ) (S : Finset (Tuple ι))
        (β : Tuple ι → ℂ) (W : 𝓢(ℝ,ℂ)) (X K B : ℝ),
      1≤X → 0≤K → 0≤B →
      (∀ v∈S,finiteTupleProduct v≠0 → ‖β v‖≤B) →
      (∀ I∈supportedColumns (finiteColumns S),finiteColumnCoefficient S β I≠0 →
        (Ideal.absNorm I:ℝ)≤X) →
      ‖zeroEnergy η m A t (finiteColumns S) (finiteColumnCoefficient S β) W K‖ ≤
        C*K*B^2*‖paperRadialFourier W 0‖*X^(1+ε) := by
  let δ := ε/(4*(N+2:ℕ))
  have hδ : 0<δ := by positivity
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  obtain ⟨C,hC,hc⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Ideal O)) (hS : ∀ I ∈ S, Supported I) (c : Ideal O → ℂ) (X K B : ℝ), 1 ≤ X → 0 ≤ K → 0 ≤ B → (∀ I ∈ S, (Ideal.absNorm I : ℝ) ≤ X) → (∀ I ∈ S, ‖c I‖ ≤ B) → ‖idealZeroEnergy S hS c K‖ ≤ C * K * B ^ 2 * X ^ (1 + ε/2) by
      obtain ⟨C, hC, hc⟩ := first_zero_sum_bound (ε/2 / 2) (by positivity)
      refine ⟨C, hC, ?_⟩
      intro S hS c X K B hX hK hB hN hd
      have hNpair (p : S × S) (_hp : p ∈ Finset.univ) :
          Ideal.absNorm (Ideal.span {idealColumn S p.1} * Ideal.span {idealColumn S p.2}) ≤ X ^ 2 := by
        rw [idealColumn_span, idealColumn_span, map_mul, Nat.cast_mul, pow_two]
        exact mul_le_mul (hN _ p.1.property) (hN _ p.2.property) (Nat.cast_nonneg _) (by linarith)
      have hdPair (p : S × S) (_hp : p ∈ (Finset.univ : Finset (S × S))) :
          ‖c p.1.val * star (c p.2.val)‖ ≤ B ^ 2 := by
        rw [norm_mul, norm_star, pow_two]
        exact mul_le_mul (hd _ p.1.property) (hd _ p.2.property) (norm_nonneg _) hB
      simpa only [idealZeroEnergy, Fintype.sum_prod_type, show (X ^ 2) ^ (1 / 2 + ε/2 / 2) = X ^ (1 + ε/2) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
          ring] using hc Finset.univ _ _
                (idealColumn_supported S hS) (idealColumn_supported S hS)
                _ _ K _
                (by nlinarith) hK (sq_nonneg _) (by
                    intro p _ q _ he
                    grind [idealColumn_span]) hNpair hdPair
  refine ⟨C*((1+D)^(N+2))^2,by positivity,?_⟩
  intro ι _ hi η m A t S β W X K B hX hK hB hβ hN
  let c := finiteColumnCoefficient S β
  let Q := activeColumns (finiteColumns S) c
  have hQ : ∀ I∈Q,Supported I := activeColumns_supported _ _
  have hX0 := zero_lt_one.trans_le hX
  have hNX (I : Ideal O) (hI : I∈Q) : Ideal.absNorm I ≤X :=
    hN I (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
  have hcoeff (I : Ideal O) (hI : I∈Q) :
      ‖c I*rowWeight η m A 1 t I‖ ≤ B*((1+D)^(N+2)*X^(ε/4)) := by
    have hI0 := (hQ I hI).1
    have hdI : (idealDivisors I).card ≤ (1+D)*X^δ := by
      apply (hd I hI0).trans
      apply mul_le_mul (by linarith)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hNX I hI) hδ.le) (by positivity) (by positivity)
    have hp : ((1+D)*X^δ)^(N+2) = (1+D)^(N+2)*X^(ε/4) := by
      rw [mul_pow,←Real.rpow_mul_natCast hX0.le,show δ*(N+2:ℕ)=ε/4 by grind]
    rw [norm_mul]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one η m A 1 t I hI0) (norm_nonneg _)
      _ = _ := mul_one _
      _ ≤ _ :=
        finiteColumnCoefficient_norm_le S β B hB hβ I hI0
      _ ≤ _ := by gcongr
      _ ≤ B*((1+D)*X^δ)^(N+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith [Real.one_le_rpow hX hδ.le]) (by omega)) hB
      _ = _ := by grind
  rw [zeroEnergy_eq_active_original,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hc Q hQ _
        X K _ hX hK (by positivity) hNX hcoeff) (norm_nonneg _)).trans_eq
  have hxpow : (X^(ε/4))^2*X^(1+ε/2)=X^(1+ε) := by
    rw [←Real.rpow_mul_natCast hX0.le,←Real.rpow_add hX0]
    congr 1
    ring
  grind
