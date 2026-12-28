module

public import OAI.NumberTheory.DirichletL.Eisenstein.SeedDefects

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace SecondPassArithmetic

section

variable {ι : Type*} [DecidableEq ι] (P : ι → Ideal O)
  [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)

include hinj

theorem primeIdealProduct_emultiplicity (S) (v : ι → ℕ) (i) :
    emultiplicity (P i) (∏ j ∈ S, P j ^ v j) = if i ∈ S then (v i : ℕ∞) else 0 := by
  have hp (j : ι) : Prime (P j) := Ideal.prime_of_isPrime (NeZero.ne (P j)) inferInstance
  rw [Finset.emultiplicity_prod (hp i)]
  have hz (j : ι) (hji : j ≠ i) : emultiplicity (P i) (P j ^ v j) = 0 := by
    rw [emultiplicity_pow (hp i), emultiplicity_eq_zero_of_irreducible_ne
      (hp i).irreducible (hp j).irreducible (fun he => hji (hinj he).symm), mul_zero]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,Finset.sum_eq_single i]
    · exact emultiplicity_pow_self_of_prime (hp i) (v i)
    · grind
    grind
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    grind

theorem primeIdealProduct_exponents_eq
    (B C) (v w : ι → ℕ)
    (hv : ∀ i, i ∉ B → v i = 0) (hw : ∀ i, i ∉ C → w i = 0)
    (heq : ∏ i ∈ B, P i ^ v i = ∏ i ∈ C, P i ^ w i) : v = w := by
  funext i
  have he := congrArg (emultiplicity (P i)) heq
  rw [primeIdealProduct_emultiplicity P hinj,primeIdealProduct_emultiplicity P hinj, show (if i ∈ B then (v i : ℕ∞) else 0) = (v i : ℕ∞) by by_cases h : i ∈ B <;> simp [h,hv i],show (if i ∈ C then (w i : ℕ∞) else 0) = w i by by_cases h : i ∈ C <;> simp [h,hw i]] at he
  exact_mod_cast he

end

theorem primeProduct_span_exponents_eq {ι : Type*} [DecidableEq ι]
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (B C : Finset ι) (v w : ι → ℕ)
    (hv : ∀ i, i ∉ B → v i = 0) (hw : ∀ i, i ∉ C → w i = 0)
    (heq : Ideal.span {FirstPassCubeLabels.primeProduct p B v} =
      Ideal.span {FirstPassCubeLabels.primeProduct p C w}) : v = w := by
  apply primeIdealProduct_exponents_eq (fun i => Ideal.span {p i}) hinj B C v w hv hw
  simpa only [FirstPassCubeLabels.primeProduct,FiniteGaussPhase.span_finset_prod,
    ←Ideal.span_singleton_pow] using heq

end SecondPassArithmetic

namespace CanonicalQuadraticSieve

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson IdealMobiusDivisorSum

theorem divisor_dyadic_sum_le (S T) (N)
    (f : Ideal O → Ideal O → ℝ) (C) (hC : 0 ≤ C)
    (hb : ∀ j k : Fin (columnDyadicLength N + 1),
      (divisorDyadicBin S N j).Nonempty → (divisorDyadicBin T N k).Nonempty →
      ∑ D ∈ divisorDyadicBin S N j, ∑ E ∈ divisorDyadicBin T N k, f D E ≤ C) :
    ∑ D ∈ S, ∑ E ∈ T, f D E ≤ (columnDyadicLength N + 1 : ℕ) ^2 * C := by
  rw [sum_divisorDyadicRectangles S T N f]
  calc
    _ ≤ ∑ j : Fin (columnDyadicLength N + 1), ∑ k : Fin (columnDyadicLength N + 1), C := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases hS : (divisorDyadicBin S N j).Nonempty
      · by_cases hT : (divisorDyadicBin T N k).Nonempty
        · grind
        · simpa only [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, Finset.sum_const_zero] using hC
      · simpa only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty] using hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]; ring

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

def largePrincipalWindow (S T : Finset (Ideal O))
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (M : ℝ) (P : Ideal O → m → Prop) : ℝ := by
  classical
  exact ∑ D ∈ S, ∑ E ∈ T, ∑ i, if P (D*E) i then
    (Real.sqrt (M / (Ideal.absNorm (rows i) : ℝ)) /
      ((Ideal.absNorm D : ℝ)*(Ideal.absNorm E : ℝ))) *
      ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k‖ else 0

variable {α : ℝ} (hexp : HasSieveExponent α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε) (S T : Finset (Ideal O))

theorem HasSieveExponent.large_principal_window
    (D₁ D₂ B N M V : ℝ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hM : 0 < M) (hV : 0 ≤ V) (hD₁N : D₁ ≤ N) (hD₂N : D₂ ≤ N)
    (hS : ∀ D ∈ S, D₁ ≤ Ideal.absNorm D ∧ Ideal.absNorm D ≤ 2*D₁)
    (hT : ∀ E ∈ T, D₂ ≤ Ideal.absNorm E ∧ Ideal.absNorm E ≤ 2*D₂)
    (rows) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B/2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (hleft : ∀ j, Admissible (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (a : n → ℂ) (b : p → ℂ) (P : Ideal O → m → Prop)
    (hP : ∀ D ∈ S, ∀ E ∈ T, ∀ i, P (D*E) i →
      Real.sqrt (M/B)*N ≤ V/4 * Ideal.absNorm (D*E)) :
    largePrincipalWindow S T rows left right a b M P ≤
      2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
        (V+Real.sqrt M*B^(α-1/2)) := by
  classical
  by_cases hc : Real.sqrt (M/B)*N ≤ V*(D₁*D₂)
  · exact (show largePrincipalWindow S T rows left right a b M P ≤ principalCorrectionAt S T rows left right a b M by
      classical
      unfold principalCorrectionAt
      rw [sum_two_subtype_pools S T (fun D E => ∑ i,
        Real.sqrt (M/ Ideal.absNorm (rows i))/(Ideal.absNorm D * Ideal.absNorm E) *
          ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k‖)]
      unfold largePrincipalWindow
      apply Finset.sum_le_sum
      intro D _
      apply Finset.sum_le_sum
      intro E _
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> first | exact le_rfl | positivity).trans
      (by
          have hb := by
              have hh := canonical_original_divisor_block_phase_bound ε hε S T D₁ D₂ B N hD₁ hD₂ hN hS hT
                rows left right hr hl hri (fun i => ⟨(hrows i).1, (hrows i).2.2⟩) hleft hright a b
                (fun _ => 0) (fun _ => 0) 0
              simp only [zero_add, OAI.FourierBridge.logPhase_zero, mul_one] at hh
              have heq : ∑ D : S, ∑ E : T, ∑ i, ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k‖ =
                  ∑ D ∈ S, ∑ E ∈ T, ∑ i, ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k‖ := by
                rw [Finset.sum_coe_sort S (fun D => ∑ E : T, ∑ i, ‖∑ j, ∑ k, originalTerm rows left right a b D E.val i j k‖)]
                apply Finset.sum_congr rfl
                intro D hD
                exact Finset.sum_coe_sort T (fun E => ∑ i, ‖∑ j, ∑ k, originalTerm rows left right a b D E i j k‖)
              have hp := principal_middle_prefactor_sum S T rows
                (fun D E i => ‖∑ j, ∑ k, originalTerm rows left right a b D.val E.val i j k‖)
                (fun _ _ _ => norm_nonneg _) M B D₁ D₂ hM (by linarith) (by linarith) (by linarith)
                (fun i => (hrows i).2.1) (fun D hD => (hS D hD).1) (fun E hE => (hT E hE).1)
              change principalCorrectionAt S T rows left right a b M ≤ _ at hp
              rw [heq] at hp
              exact hp.trans (mul_le_mul_of_nonneg_left hh (by positivity))
          have hf := divisorEnergyFactor_nonneg ε hε N a b
          have hconst := (divisorExponentConstant_pos hexp deltaLoss hδ).le
          calc
            _ ≤ _ :=
              hb.trans (mul_le_mul_of_nonneg_left (divisor_cost_with_constant hexp deltaLoss hδ ε hε B N D₁ D₂ hB hN hD₁ hD₂ hD₁N hD₂N a b) (by positivity))
            _ = 2 * divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
                (Real.sqrt (M / B) / (D₁ * D₂) * (N + B ^ α * (D₁ * D₂))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (show √(M / B) / (D₁ * D₂) * (N + B ^ α * (D₁ * D₂)) ≤ V + √(M / B) * B ^ α by
                  calc
                    _ = _ := by field_simp
                    _ ≤ _ := add_le_add ((div_le_iff₀ (by positivity)).mpr hc) le_rfl) (by positivity)
            _ = _ := by rw [sqrt_div_mul_rpow M B α hM.le (by linarith)])
  · rw [show largePrincipalWindow S T rows left right a b M P = 0 by
        unfold largePrincipalWindow
        apply Finset.sum_eq_zero
        intro D hD
        apply Finset.sum_eq_zero
        intro E hE
        apply Finset.sum_eq_zero
        intro i _
        have hn : ¬P (D*E) i := by
          intro hp
          apply hc
          have hhi : Ideal.absNorm (D*E) ≤ 4*(D₁*D₂) := by
            rw [map_mul, Nat.cast_mul]
            calc
              _ ≤ _ := mul_le_mul (hS D hD).2 (hT E hE).2 (by positivity) (by linarith)
              _ = _ := by ring
          nlinarith [hP D hD E hE i hp]
        grind]
    have he := divisorEnergyFactor_nonneg ε hε N a b
    have hd := (divisorExponentConstant_pos hexp deltaLoss hδ).le
    positivity

theorem HasSieveExponent.large_principal_pool
    (B N M V : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hV : 0 ≤ V)
    (hS : ∀ D ∈ S, 1 ≤ (Ideal.absNorm D:ℝ) ∧ Ideal.absNorm D ≤ N)
    (hT : ∀ E ∈ T, 1 ≤ (Ideal.absNorm E:ℝ) ∧ Ideal.absNorm E ≤ N)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B/2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (hleft : ∀ j, Admissible (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (a : n → ℂ) (b : p → ℂ) (P)
    (hP : ∀ D ∈ S, ∀ E ∈ T, ∀ i, P (D*E) i →
      Real.sqrt (M/B)*N ≤ V/4 * Ideal.absNorm (D*E)) :
    largePrincipalWindow S T rows left right a b M P ≤
      ((columnDyadicLength N+1:ℕ):ℝ)^2 *
        (2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
          (V+Real.sqrt M*B^(α-1/2))) := by
  classical
  apply divisor_dyadic_sum_le S T N _ _
  · have he := divisorEnergyFactor_nonneg ε hε N a b
    have hd := (divisorExponentConstant_pos hexp deltaLoss hδ).le
    positivity
  · intro j k hj hk
    exact hexp.large_principal_window deltaLoss hδ ε hε (divisorDyadicBin S N j) (divisorDyadicBin T N k)
      (divisorDyadicScale j.val) (divisorDyadicScale k.val) B N M V
      (divisorDyadicScale_ge_one _) (divisorDyadicScale_ge_one _) hB hN hM hV
      (divisorDyadicBin_scale_le S N hS j hj) (divisorDyadicBin_scale_le T N hT k hk)
      (divisorDyadicBin_bounds S N hS j) (divisorDyadicBin_bounds T N hT k)
      rows left right hr hl hri hrows hleft hright a b P
      (fun D hD E hE i hp => hP D (Finset.mem_filter.mp hD).1 E (Finset.mem_filter.mp hE).1 i hp)

end

open ConcretePrimeRowBridge EisensteinSchwartzPoisson IdealMobiusDivisorSum

theorem finite_principal_triangle
    {m n p D } [Fintype m] [Fintype n] [Fintype p] [Fintype D]
    (muCoefficient : D → ℂ) (hμ : ∀ d, ‖muCoefficient d‖ ≤ 1) (A : m → n → p → D → ℂ) :
    ‖∑ i, ∑ j, ∑ k, ∑ d, muCoefficient d * A i j k d‖ ≤
      ∑ i, ∑ d, ‖∑ j, ∑ k, A i j k d‖ := by
  classical
  rw [show ∑ i, ∑ j, ∑ k, ∑ d, muCoefficient d * A i j k d = ∑ i, ∑ d, muCoefficient d * ∑ j, ∑ k, A i j k d by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset p)) (t := (Finset.univ : Finset D)),
        Finset.sum_comm (s := (Finset.univ : Finset n)) (t := Finset.univ)]
      simp only [Finset.mul_sum]]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hμ d)

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

def principalDivisorCorrection (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (M : ℝ) (P : Ideal O → m → Prop) : ℂ := by
  classical
  exact ∑ i, ∑ j, ∑ k, originalTerm rows left right a b 1 1 i j k *
    ∑ d ∈ idealDivisors (left j*right k), if P d i then
      (UniqueFactorizationMonoid.moebius d : ℂ) *
        ((Real.sqrt (M/(Ideal.absNorm (rows i):ℝ))/(Ideal.absNorm d:ℝ):ℝ):ℂ) else 0

def largePrincipalProductAt (K : Finset (Ideal O))
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (a : n → ℂ) (b : p → ℂ) (M : ℝ) (P : Ideal O → m → Prop) : ℝ := by
  classical
  exact ∑ i, ∑ d ∈ K, if P d i then
    ‖∑ j, ∑ k, if d ∣ left j*right k then originalTerm rows left right a b 1 1 i j k *
      ((Real.sqrt (M/(Ideal.absNorm (rows i):ℝ))/(Ideal.absNorm d:ℝ):ℝ):ℂ) else 0‖ else 0

theorem HasSieveExponent.principal_divisor_correction {α } (hexp : HasSieveExponent α)
    (deltaLoss) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M V : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hV : 0 ≤ V)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Admissible (rows i) ∧ B/2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (hleft : ∀ j, Admissible (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (a : n → ℂ) (b : p → ℂ) (P)
    (hP : ∀ d i, P d i → Real.sqrt (M/B)*N ≤ V/4 * Ideal.absNorm d) :
    ‖principalDivisorCorrection rows left right a b M P‖ ≤
      ((columnDyadicLength N+1:ℕ):ℝ)^2 *
        (2*divisorEnergyFactor ε hε N a b*(divisorExponentConstant hexp deltaLoss hδ*(B*N)^deltaLoss)*
          (V+Real.sqrt M*B^(α-1/2))) := by
  let S := columnDivisorPool left
  let T := columnDivisorPool right
  let pairCols : n × p → Ideal O := fun x => left x.1*right x.2
  let K := columnDivisorPool pairCols
  have hl0 : ∀ j, left j ≠ 0 := fun j => (hleft j).1.1
  have hr0 := fun k => (hright k).1.1
  calc
    _ ≤ _ :=
      show ‖principalDivisorCorrection rows left right a b M P‖ ≤ largePrincipalProductAt K rows left right a b M P by
          classical
          let A : m → n → p → K → ℂ := fun i j k d => if P d.val i then
            if d.val ∣ left j*right k then originalTerm rows left right a b 1 1 i j k *
              ((Real.sqrt (M/(Ideal.absNorm (rows i):ℝ))/(Ideal.absNorm d.val:ℝ):ℝ):ℂ) else 0 else 0
          have he : principalDivisorCorrection rows left right a b M P =
              ∑ i, ∑ j, ∑ k, ∑ d : K, (UniqueFactorizationMonoid.moebius d.val : ℂ)*A i j k d := by
            unfold principalDivisorCorrection
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            rw [← divisorPool_filter K (left j*right k) (mul_ne_zero (hl0 j) (hr0 k)) ((fun j k d hd => mem_columnDivisorPool_of_dvd pairCols (fun x => mul_ne_zero (hl0 x.1) (hr0 x.2)) (j,k) d hd) j k),
              Finset.sum_filter, Finset.mul_sum]
            rw [Finset.sum_coe_sort K (fun d => (UniqueFactorizationMonoid.moebius d:ℂ)*
              if P d i then if d ∣ left j*right k then originalTerm rows left right a b 1 1 i j k *
                ((Real.sqrt (M/(Ideal.absNorm (rows i):ℝ))/(Ideal.absNorm d:ℝ):ℝ):ℂ) else 0 else 0)]
            grind
          rw [he]
          apply (finite_principal_triangle (fun d : K => (UniqueFactorizationMonoid.moebius d.val:ℂ))
            (fun d => QuadraticInitialBound.norm_ideal_moebius_le_one d.val) A).trans_eq
          unfold largePrincipalProductAt
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_coe_sort K (fun d => ‖∑ j, ∑ k, if P d i then
            if d ∣ left j*right k then originalTerm rows left right a b 1 1 i j k *
              (Real.sqrt (M/ Ideal.absNorm (rows i))/ Ideal.absNorm d :ℝ) else 0 else 0‖)]
          apply Finset.sum_congr rfl
          intro d _
          by_cases hd : P d i <;> simp only [hd, ite_true, ite_false, Finset.sum_const_zero, norm_zero]
    _ ≤ _ :=
      show largePrincipalProductAt K rows left right a b M P ≤ largePrincipalWindow S T rows left right a b M (fun d i => d ∈ K ∧ P d i) by
          classical
          have hp (i : m) := originalColumnSum_divisor_rectangles K S T rows left right a b i
            hl0 hr0 (mem_columnDivisorPool_of_dvd left hl0) (mem_columnDivisorPool_of_dvd right hr0) P
            (fun d i _ _ => (Real.sqrt (M/ Ideal.absNorm (rows i))/ Ideal.absNorm d :ℝ))
          apply (Finset.sum_le_sum (fun i _ => hp i)).trans_eq
          unfold largePrincipalWindow
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro D _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro E _
          apply Finset.sum_congr rfl
          intro i _
          by_cases hd : D*E ∈ K
          · by_cases hi : P (D*E) i
            · simp only [hd, hi, and_self, ite_true, map_mul, Nat.cast_mul]
              simp only [←Finset.sum_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (show 0 ≤ Real.sqrt (M/ Ideal.absNorm (rows i))/
                  (Ideal.absNorm D * Ideal.absNorm E) by positivity)]
              ring
            · simp only [hd, hi, and_false, ite_true, ite_false]
          · simp only [hd, false_and, ite_false]
    _ ≤ _ := hexp.large_principal_pool deltaLoss hδ ε hε S T B N M V hB hN hM hV
      (columnDivisorPool_norm_bounds left hl0 N (fun j => (hleft j).2))
      (columnDivisorPool_norm_bounds right hr0 N (fun k => (hright k).2))
      rows left right hr hl hri hrows hleft hright a b _
      (fun D _ E _ i hp => hP _ i hp.2)

end CanonicalQuadraticSieve

namespace SecondPassArithmetic

section

open FirstPassCubeLabels (primeProduct aLabel)

@[ext] structure CubeCoordinates (ι : Type*) where
  leftExponent : ι →₀ ℕ
  rightExponent : ι →₀ ℕ
  leftDivisor : Finset ι
  rightDivisor : Finset ι

namespace CubeCoordinates

variable {ι : Type*} [DecidableEq ι]

section
variable (x : CubeCoordinates ι)

def support  :=
  x.leftExponent.support ∪ x.rightExponent.support

section
variable (i : ι)

def leftBit  := decide (i ∈ x.leftDivisor)

def rightBit  := decide (i ∈ x.rightDivisor)

end

def Admissible  :=
  x.leftDivisor ⊆ x.support ∧ x.rightDivisor ⊆ x.support

section
variable (i : ι)

theorem support_pos (hi : i ∈ x.support) :
    0 < x.leftExponent i+x.rightExponent i := by
  simp only [support,Finset.mem_union,Finsupp.mem_support_iff] at hi
  omega

section
variable (hi : i ∉ x.support)
include hi

theorem left_off :
    x.leftExponent i=0 := by
  by_contra hv
  exact hi (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hv))

theorem right_off :
    x.rightExponent i=0 := by
  by_contra hv
  exact hi (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hv))

end

end

end

variable (p : ι → O) (x : CubeCoordinates ι) (hx : x.Admissible)
include hx

theorem aLabel_left :
    aLabel p x.support x.leftBit = ∏ i ∈ x.leftDivisor,p i := by
  simp only [aLabel,primeProduct,leftBit,FirstPassCubeLabels.bit,decide_eq_true_eq]
  simp_rw [apply_ite, pow_one, pow_zero]
  rw [← Finset.prod_filter]
  have he : x.support.filter (fun i => i ∈ x.leftDivisor)=x.leftDivisor := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => hx.1 hi)
  grind

theorem aLabel_right :
    aLabel p x.support x.rightBit = ∏ i ∈ x.rightDivisor,p i := by
  simp only [aLabel,primeProduct,rightBit,FirstPassCubeLabels.bit,decide_eq_true_eq]
  simp_rw [apply_ite, pow_one, pow_zero]
  rw [← Finset.prod_filter]
  have he : x.support.filter (fun i => i ∈ x.rightDivisor)=x.rightDivisor := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => hx.2 hi)
  grind

end CubeCoordinates

end

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hinj : Function.Injective (fun i => Ideal.span {p i}))

include hinj
