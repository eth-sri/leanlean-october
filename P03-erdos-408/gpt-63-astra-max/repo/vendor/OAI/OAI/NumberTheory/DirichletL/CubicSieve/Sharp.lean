module

public import OAI.NumberTheory.DirichletL.CubicSieve.B2Growth
public import OAI.NumberTheory.DirichletL.CubicSieve.DescendantBounds
public import OAI.NumberTheory.DirichletL.CubicDyadicDecay
public import OAI.NumberTheory.DirichletL.CubicSieve.ColumnShells
public import OAI.NumberTheory.DirichletL.HeathBrownIteration

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

section
open scoped Classical
open SecondPassArithmetic EisensteinSchwartzPoisson SevenEighths.CubicDyadicDecay

theorem HasCubicExponent.frequencyCost_bound {ξ : ℝ} (h : HasCubicExponent ξ)
    (hξ : (4/3 : ℝ) ≤ ξ) (hξ2 : ξ ≤ 2) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ C ε : ℝ, 0 ≤ C → ∀ hε : 0 < ε,
      ∀ X Y : ℝ, 0 < X → 1 ≤ Y →
        frequencyCost C ε hε X Y ≤
          X*(2/Y)*‖paperRadialFourier rowMajorant 0‖ +
          2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A * Y^ε *
            (Y^(3*δ)*X^(-δ) * (decayConstant (1/3+δ)*(X*Y) ^ᵣ (2/3) +
              decayConstant (ξ+δ)*X^(1-ξ)*Y^(2*ξ-1))) := by
  obtain ⟨A,hA,hb⟩ := h.full_element_bound hξ δ hδ
  refine ⟨A,hA,?_⟩
  intro C ε hC hε X Y hX hY
  have hY0 : 0 < Y := by linarith
  have hs := sieve_poisson_bound (elementSieveNorm · Y) A X Y δ ξ hA.le hX hY0
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun K hK => elementSieveNorm_nonneg K Y)
    fun K hK => by grind
  have hfac : 0 ≤ 2*C*IdealCoprimeSieveOperator.supportConstant ε hε*Y^ε := by
    have hp := IdealCoprimeSieveOperator.supportConstant_pos ε hε |>.le
    positivity
  have he := add_le_add_left (mul_le_mul_of_nonneg_left hs hfac) <| X*(2/Y)*‖paperRadialFourier rowMajorant 0‖
  convert he using 1 <;> try dsimp only [frequencyCost, frequencyMajorant]
  all_goals ring

theorem frequencyCost_descendant_of_bound (C ε A δ ξ M N d e : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) (hξ : 1 ≤ ξ) (hα3 : 1/3+δ < 3) (hβ3 : ξ+δ < 3)
    (hM : 0 < M) (hN : 0 < N) (he : 1 ≤ e) (hed : e ≤ d) (hdN : d ≤ N)
    (hb : frequencyCost C ε hε (M/e) (N/d) ≤
      M/e*(2/(N/d))*‖paperRadialFourier rowMajorant 0‖ +
      2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A*(N/d)^ε*
        ((N/d)^(3*δ)*(M/e)^(-δ) *
          (decayConstant (1/3+δ)*(M/e*(N/d)) ^ᵣ (2/3) +
            decayConstant (ξ+δ)*(M/e)^(1-ξ)*(N/d)^(2*ξ-1)))) :
    frequencyCost C ε hε (M/e) (N/d) ≤
      2*M*‖paperRadialFourier rowMajorant 0‖ +
      2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A*N^ε*
        (N^(3*δ)*M^(-δ) *
          (decayConstant (1/3+δ)*(M*N) ^ᵣ (2/3) +
            decayConstant (ξ+δ)*M^(1-ξ)*N^(2*ξ-1))) := by
  have hd := he.trans hed
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  have hp := decayConstant_pos (1/3+δ) (by linarith) hα3 |>.le
  have hq := decayConstant_pos (ξ+δ) (by linarith) hβ3 |>.le
  have henv := poisson_envelope_descendant_le M N e d δ ξ
    (decayConstant <| 1/3+δ) (decayConstant <| ξ+δ) hM hN he hed hδ hξ hp hq
  have hny := Real.rpow_le_rpow (by positivity) (div_le_self hN.le hd) hε.le
  have hfac : 0 ≤ 2*C*IdealCoprimeSieveOperator.supportConstant ε hε*A := by
    have hp := IdealCoprimeSieveOperator.supportConstant_pos ε hε |>.le
    positivity
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (descendant_unit_scale_le M N d e hM.le hN hd he hdN) <| norm_nonneg _
  · apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hny hfac
    · exact henv
    · positivity
    · positivity

lemma poisson_envelope_absorb (M N δ ε ξ H Z P Q : ℝ)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    2*M*Z + H*N^ε*(N^(3*δ)*M^(-δ)*
      (P*(M*N) ^ᵣ (2/3)+Q*M^(1-ξ)*N^(2*ξ-1))) ≤
        (2*Z+H*(P+Q))*N^(3*δ+ε)*(M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1)) := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  let X := (M*N) ^ᵣ (2/3)
  let Y := M^(1-ξ)*N^(2*ξ-1)
  let S := M+X+Y
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hshape : P*X+Q*Y ≤ (P+Q)*S := by
    dsimp only [S]
    nlinarith [mul_nonneg hP hM0.le, mul_nonneg hQ hM0.le, mul_nonneg hP hY, mul_nonneg hQ hX]
  have hsmall : M^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM <| by linarith
  have hloss : 1 ≤ N^(3*δ+ε) := Real.one_le_rpow hN <| by positivity
  have hunit : 2*M*Z ≤ 2*Z*N^(3*δ+ε)*S := by
    have hmS : M ≤ S := by dsimp [S]; linarith
    calc
      _ = 2*Z*M := by ring
      _ ≤ 2*Z*S := mul_le_mul_of_nonneg_left hmS <| by positivity
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*Z) hS) (sub_nonneg.mpr hloss)]
  have htail : H*N^ε*(N^(3*δ)*M^(-δ)*(P*X+Q*Y)) ≤
      H*(P+Q)*N^(3*δ+ε)*S := by
    have hs : M^(-δ)*(P*X+Q*Y) ≤ (P+Q)*S :=
      mul_le_of_le_one_left (by positivity) hsmall |>.trans hshape
    have hpow : N^ε*N^(3*δ) = N^(3*δ+ε) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    calc
      _ = H*(N^ε*N^(3*δ))*(M^(-δ)*(P*X+Q*Y)) := by ring
      _ ≤ H*(N^ε*N^(3*δ))*((P+Q)*S) := mul_le_mul_of_nonneg_left hs <| by positivity
      _ = _ := by rw [hpow]; ring
  have hh := add_le_add hunit htail
  convert hh using 1 <;> dsimp only [S,X,Y] <;> ring

end

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve IdealMobiusDivisorSum
open SecondPassArithmetic EisensteinSchwartzPoisson SevenEighths.CubicDyadicDecay

theorem HasCubicExponent.annular_improved {ξ : ℝ} (h : HasCubicExponent ξ)
    (hξ : (4/3 : ℝ) ≤ ξ) (hξ2 : ξ ≤ 2)
    (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : Type} [Fintype n] [DecidableEq n]
      (M N : ℝ), 1 ≤ M → 1 ≤ N → ∀ (cols : n → EisIdeal), Function.Injective cols →
      (∀ j, Admissible <| cols j) →
      (∀ j, N/2 ≤ 𝒩 (cols j) ∧ 𝒩 (cols j) ≤ N) →
      ∀ (a : n → ℂ) (R : Finset Eis),
        (∀ z ∈ R, 𝒩 ⟮z⟯ ≤ M) →
        (∑ z ∈ R, ‖∑ j, cubicRow (cols j) z*a j‖^2) ≤
          K*N^(6*θ)*(M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1))*∑ j, ‖a j‖^2 := by
  obtain ⟨C,hC,hcf⟩ := cubic_common_factor_frequency_bound
  obtain ⟨A,hA,hfb⟩ := h.frequencyCost_bound hξ hξ2 θ hθ hθsmall
  let Z := ‖paperRadialFourier rowMajorant 0‖
  let P := decayConstant <| 1/3+θ
  let Q := decayConstant <| ξ+θ
  let H := 2*C*IdealCoprimeSieveOperator.supportConstant θ hθ*A
  let V := 1+2*Z+H*(P+Q)
  let Dv := DivisorBlockCauchy.divisorConstant θ hθ
  have hZ : 0 ≤ Z := norm_nonneg _
  have hP : 0 ≤ P := decayConstant_pos _ (by linarith) (by linarith) |>.le
  have hQ : 0 ≤ Q := decayConstant_pos _ (by linarith) (by linarith) |>.le
  have hH : 0 ≤ H := by
    dsimp [H]
    have hs := IdealCoprimeSieveOperator.supportConstant_pos θ hθ |>.le
    positivity
  have hDv := DivisorBlockCauchy.divisorConstant_pos θ hθ
  refine ⟨V*Dv^2, by positivity, ?_⟩
  intro n _ _ M N hM hN cols hinj hc hcols a R hR
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  let S := M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let U := V*N^(4*θ)*S
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hcost (D : EisIdeal) (hD : D ∈ gcdPool cols) (E : EisIdeal) (hE : E ∈ idealDivisors D) :
      frequencyCost C θ hθ (M/𝒩 E) (N/𝒩 D) ≤ U := by
    have hc0 (j : n) : cols j ≠ 0 := primaryGenerator_ne_zero_ideal _ (hc j).2
    have hD0 := gcdPool_ne_zero cols hc0 D hD
    have hDE := mem_idealDivisors hD0 |>.mp hE
    have he1 : 1 ≤ 𝒩 E := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| ne_zero_of_dvd_ne_zero hD0 hDE
    have hed : 𝒩 E ≤ 𝒩 D := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD0)
        <| map_dvd Ideal.absNorm hDE
    have hdN := columnDivisorPool_norm_bounds cols hc0 N (fun j => hcols j |>.2) D
      (gcdPool_subset_columnDivisorPool cols hc0 hD) |>.2
    have hd0 : 0 < 𝒩 D := by linarith
    have hh := hfb C θ hC hθ (M/𝒩 E) (N/𝒩 D)
      (div_pos hM0 <| by linarith) <| one_le_div hd0 |>.mpr hdN
    have hd := frequencyCost_descendant_of_bound C θ A θ ξ M N
      (Ideal.absNorm D) (Ideal.absNorm E) hC hθ hA.le hθ.le (by linarith)
      (by linarith) (by linarith) hM0 hN0 he1 hed hdN hh
    have hb := poisson_envelope_absorb M N θ θ ξ H Z P Q hM hN hθ.le hθ.le hH hZ hP hQ
    rw [show 3*θ+θ = 4*θ by ring] at hb
    apply hd.trans hb |>.trans
    change (2*Z+H*(P+Q))*N^(4*θ)*S ≤ V*N^(4*θ)*S
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) <| Real.rpow_nonneg hN0.le _) hS
  have henergy := hcf θ hθ M N hM0 cols hinj hc hcols a R hR |>.trans
    <| common_factor_uniform_cost C θ U M N hθ hU hN0.le cols hc (fun j => hcols j |>.2) a hcost
  have hp : N^(4*θ)*(N^θ)^2 = N^(6*θ) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ _ := henergy
    _ = V*Dv^2*(N^(4*θ)*(N^θ)^2)*S*∑ j, ‖a j‖^2 := by dsimp [U]; ring
  rw [hp]

lemma improved_shape_shell (M N Y ξ : ℝ) (hM : 0 < M) (hN : 0 < N) (hY : 0 ≤ Y)
    (hYN : Y ≤ 2*N) (hξ : 1 ≤ ξ) (hξ2 : ξ ≤ 2) :
    M+(M*Y) ^ᵣ (2/3)+M^(1-ξ)*Y^(2*ξ-1) ≤
      8*(M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1)) := by
  have hp : (2:ℝ) ^ᵣ (2/3) ≤ 8 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (2/3 : ℝ)≤3)
    norm_num at hh ⊢
    exact hh
  have hq : (2:ℝ)^(2*ξ-1) ≤ 8 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      <| show 2*ξ-1 ≤ 3 by linarith
    norm_num at hh
    exact hh
  have hcross := Real.rpow_le_rpow (mul_nonneg hM.le hY)
    (mul_le_mul_of_nonneg_left hYN hM.le) (by norm_num : (0:ℝ)≤2/3)
  have hsec := Real.rpow_le_rpow hY hYN <| show 0 ≤ 2*ξ-1 by linarith
  rw [show M*(2*N) = 2*(M*N) by ring, Real.mul_rpow (by norm_num) (mul_pos hM hN).le] at hcross
  rw [Real.mul_rpow (by norm_num) hN.le] at hsec
  have hx := hcross.trans <| mul_le_mul_of_nonneg_right hp <| Real.rpow_nonneg (mul_pos hM hN).le _
  have hy := mul_le_mul_of_nonneg_left
    (hsec.trans <| mul_le_mul_of_nonneg_right hq <| Real.rpow_nonneg hN.le _)
      <| Real.rpow_nonneg hM.le <| 1-ξ
  nlinarith

lemma improved_loss_shell (N Y θ : ℝ) (hN : 0 ≤ N) (hY : 0 ≤ Y) (hYN : Y ≤ 2*N)
    (hθ : 0 ≤ θ) (hθsmall : θ ≤ 1/2) : Y^(6*θ) ≤ 8*N^(6*θ) := by
  have hh := Real.rpow_le_rpow hY hYN <| show 0 ≤ 6*θ by positivity
  rw [Real.mul_rpow (by norm_num) hN] at hh
  exact hh.trans <| mul_le_mul_of_nonneg_right (by
    have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      <| show 6*θ ≤ 3 by linarith
    norm_num at he
    exact he) <| Real.rpow_nonneg hN _

theorem HasCubicExponent.full_improved {ξ : ℝ} (h : HasCubicExponent ξ)
    (hξ : (4/3 : ℝ) ≤ ξ) (hξ2 : ξ ≤ 2)
    (θ : ℝ) (hθ : 0 < θ) (hθsmall : θ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      elementSieveNorm M N ≤ C*N^(7*θ)*
        (M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1)) := by
  obtain ⟨K,hK,hb⟩ := h.annular_improved hξ hξ2 θ hθ hθsmall
  let D := 2+1/(θ*Real.log 2)
  refine ⟨64*K*D, by positivity, ?_⟩
  intro M N hM hN
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  let cols : idealRange N → EisIdeal := fun j => j.val
  have hc (j : idealRange N) : Admissible <| cols j := mem_idealRange.mp j.property |>.1
  have hn (j : idealRange N) : 𝒩 (cols j) ≤ N := mem_idealRange.mp j.property |>.2
  let R := elementRange M
  have hR (z : Eis) (hz : z ∈ R) : 𝒩 ⟮z⟯ ≤ M :=
    mem_elementRange M z |>.mp hz |>.2
  let S := M+(M*N) ^ᵣ (2/3)+M^(1-ξ)*N^(2*ξ-1)
  apply FiniteSieveOperator.squared_norm_le_of_energy <| elementMatrix M N
  · positivity
  intro a
  have hsector (l : Fin <| columnDyadicLength N + 1) :
      (∑ z ∈ R, ‖∑ j : CubicColumnShell cols N l, cubicRow (cols j.val) z*a j.val‖^2) ≤
        64*K*N^(6*θ)*S*∑ j : CubicColumnShell cols N l, ‖a j.val‖^2 := by
    by_cases hne : Nonempty (CubicColumnShell cols N l)
    · obtain ⟨j₀⟩ := hne
      have hYN := cubicColumnShell_scale_le cols N hc hn l j₀
      have hs := hb M ((2:ℝ)^l.val) hM (one_le_pow₀ <| by norm_num)
        (fun j : CubicColumnShell cols N l => cols j.val)
        (fun j k he => Subtype.ext <| Subtype.ext he) (fun j => hc j.val)
        (fun j => cubicColumnShell_bounds cols N hc hn l j)
        (fun j => a j.val) R hR
      have hl := improved_loss_shell N ((2:ℝ)^l.val) θ hN0.le (by positivity) hYN hθ.le hθsmall.le
      have ht := improved_shape_shell M N ((2:ℝ)^l.val) ξ hM0 hN0 (by positivity) hYN
        (by linarith) hξ2
      apply hs.trans
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      convert (mul_le_mul (mul_le_mul_of_nonneg_left hl hK.le) ht (by positivity) <| by positivity) using 1; ring
    · let := not_nonempty_iff.mp hne
      simp
  have hsum := cubic_energy_column_shells cols N a R
  have hle := Finset.sum_le_sum (s := Finset.univ) fun l hl => hsector l
  rw [← Finset.mul_sum, cubicColumnShell_energy cols N a] at hle
  have he := hsum.trans <| mul_le_mul_of_nonneg_left hle <| by positivity
  have he' := he.trans <| mul_le_mul_of_nonneg_right (CanonicalQuadraticSieve.columnDyadicLength_small_power θ hθ N hN)
    <| show 0 ≤ 64*K*N^(6*θ)*S*∑ j, ‖a j‖^2 by positivity
  have hp : N^θ*N^(6*θ) = N^(7*θ) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  rw [← Finset.sum_coe_sort] at he'
  apply he'.trans_eq
  trans 64*K*D*(N^θ*N^(6*θ))*S*∑ j, ‖a j‖^2
  · dsimp [D]; ring
  · rw [hp]

end
open scoped Classical

section
variable (ξ : ℝ)

def enlargementExponent : ℝ := (6*ξ-5)/(3*ξ-1)

variable (hξ : (4/3 : ℝ) ≤ ξ)
include hξ

lemma enlargement_bounds :
    1 ≤ enlargementExponent ξ ∧ enlargementExponent ξ ≤ SevenEighths.HeathBrownIteration.step ξ := by
  have hd : 0 < 3*ξ-1 := by linarith
  constructor
  · unfold enlargementExponent
    apply one_le_div hd |>.mpr
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hd.le

lemma enlargement_cross_identity :
    (enlargementExponent ξ+1)*(2/3 : ℝ) = SevenEighths.HeathBrownIteration.step ξ := by
  have hd : 3*ξ-1 ≠ 0 := by linarith
  unfold enlargementExponent SevenEighths.HeathBrownIteration.step
  apply eq_div_iff hd |>.mpr
  grind

lemma enlargement_secondary_identity :
    enlargementExponent ξ*(1-ξ)+(2*ξ-1) = SevenEighths.HeathBrownIteration.step ξ := by
  have hd : 3*ξ-1 ≠ 0 := by linarith
  unfold enlargementExponent SevenEighths.HeathBrownIteration.step
  apply eq_div_iff hd |>.mpr
  grind

end

theorem enlarged_improved_shape (M N ξ : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hξ : (4/3 : ℝ) ≤ ξ) :
    let T := max M <| N^enlargementExponent ξ
    T+(T*N) ^ᵣ (2/3)+T^(1-ξ)*N^(2*ξ-1) ≤
      3*(M+N^SevenEighths.HeathBrownIteration.step ξ+(M*N) ^ᵣ (2/3)) := by
  let α := enlargementExponent ξ
  let β := SevenEighths.HeathBrownIteration.step ξ
  let T := max M <| N^α
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hαβ := enlargement_bounds ξ hξ |>.2
  have hNb : 0 ≤ N^β := Real.rpow_nonneg hN0.le _
  have hcross : 0 ≤ (M*N) ^ᵣ (2/3) := Real.rpow_nonneg (by positivity) _
  have ht : T ≤ M+N^β := by
    apply max_le
    · exact le_add_of_nonneg_right hNb
    · exact Real.rpow_le_rpow_of_exponent_le hN hαβ |>.trans <| le_add_of_nonneg_left hM0.le
  have hnx : (N^α*N) ^ᵣ (2/3) = N^β := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN0, ← Real.rpow_mul hN0.le, enlargement_cross_identity ξ hξ]
  have htc : (T*N) ^ᵣ (2/3) ≤ (M*N) ^ᵣ (2/3)+N^β := by
    by_cases hm : M ≤ N^α
    · grind
    · grind
  have hts : T^(1-ξ)*N^(2*ξ-1) ≤ N^β := by
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 α)
          (le_max_right M <| N^α) <| show 1-ξ ≤ 0 by linarith) <| Real.rpow_nonneg hN0.le _) <| by
        rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, enlargement_secondary_identity ξ hξ]
  linarith

theorem HasCubicExponent.improve {ξ : ℝ} (h : HasCubicExponent ξ)
    (hξ : (4/3 : ℝ) < ξ) (hξ2 : ξ ≤ 2) :
    HasCubicExponent <| SevenEighths.HeathBrownIteration.step ξ := by
  intro ε hε
  let θ := min (ε/14) (1/4 : ℝ)
  have hθ : 0 < θ := lt_min (by positivity) <| by norm_num
  have hθε : 7*θ ≤ ε := by
    have hh : θ ≤ ε/14 := min_le_left _ _
    linarith
  obtain ⟨C,hC,hb⟩ := h.full_improved hξ.le hξ2 θ hθ <| lt_of_le_of_lt (min_le_right _ _) <| by norm_num
  refine ⟨3*C, by positivity, ?_⟩
  intro M N hM hN
  let T := max M <| N^enlargementExponent ξ
  have hT : 1 ≤ T := hM.trans <| le_max_left _ _
  have hN0 : 0 < N := by linarith
  have hp : N^(7*θ) ≤ (M*N)^ε :=
    Real.rpow_le_rpow_of_exponent_le hN hθε |>.trans
      <| Real.rpow_le_rpow hN0.le (by nlinarith) hε.le
  have ht := enlarged_improved_shape M N ξ hM hN hξ.le
  exact le_trans
    (le_trans (sieveNorm_mono (le_max_left _ _) le_rfl) <| le_trans (sieveNorm_le_elementSieveNorm T N) <| hb T N hT hN)
    <| le_trans (mul_le_mul_of_nonneg_left ht <| by positivity) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) <| by positivity) <| by ring

theorem hasCubicExponent_four_thirds : HasCubicExponent (4/3 : ℝ) := by
  intro ε hε
  obtain ⟨ξ, hξ, hξ2, hξε, hx⟩ := SevenEighths.HeathBrownIteration.finite_improvement
    hasCubicExponent_initial (fun x hx hx2 hp => hp.improve hx hx2)
    <| show 0 < ε/2 by positivity
  obtain ⟨C,hC,hb⟩ := hx (ε/2) <| by positivity
  refine ⟨C,hC,?_⟩
  intro M N hM hN
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hMN := mul_pos hM0 hN0
  have hp : 1 ≤ N^(ε/2) := Real.one_le_rpow hN <| by positivity
  have hNpow : N^ξ ≤ N ^ᵣ (4/3)*N^(ε/2) := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN hξε.le
  have hcross : 0 ≤ (M*N) ^ᵣ (2/3) := Real.rpow_nonneg hMN.le _
  have hs : M+N^ξ+(M*N) ^ᵣ (2/3) ≤
      N^(ε/2)*(M+N ^ᵣ (4/3)+(M*N) ^ᵣ (2/3)) := by
    nlinarith [mul_nonneg hM0.le (sub_nonneg.mpr hp),
      mul_nonneg hcross (sub_nonneg.mpr hp)]
  have hnp : N^(ε/2) ≤ (M*N)^(ε/2) :=
    Real.rpow_le_rpow hN0.le (by nlinarith) <| by positivity
  calc
    _ ≤ _ := hb M N hM hN
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hs <| by positivity
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnp <| by positivity) <| by positivity) (by
      trans C*((M*N)^(ε/2)*(M*N)^(ε/2))*(M+N ^ᵣ (4/3)+(M*N) ^ᵣ (2/3))
      · ring
      · rw [show (M*N)^(ε/2)*(M*N)^(ε/2) = (M*N)^ε by
          rw [← Real.rpow_add hMN]
          congr 1
          ring])

lemma four_thirds_le_cross (M N : ℝ) (_hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M) :
    N ^ᵣ (4/3) ≤ (M*N) ^ᵣ (2/3) := by
  have hN0 : 0 ≤ N := by linarith
  exact le_of_eq_of_le (by
      rw [Real.mul_rpow hN0 hN0, ← Real.rpow_add (by linarith : 0 < N)]
      norm_num)
    <| Real.rpow_le_rpow (mul_nonneg hN0 hN0)
      (mul_le_mul_of_nonneg_right hNM hN0) <| by norm_num

theorem sieveNorm_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      sieveNorm M N ≤ C*(M*N)^ε*(M+N+(M*N) ^ᵣ (2/3)) := by
  obtain ⟨C,hC,hb⟩ := hasCubicExponent_four_thirds ε hε
  refine ⟨2*C,by positivity,?_⟩
  intro M N hM hN
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  by_cases hNM : N ≤ M
  · have hh := four_thirds_le_cross M N hM hN hNM
    calc
      _ ≤ C*(M*N)^ε*(2*(M+N+(M*N) ^ᵣ (2/3))) :=
        le_trans (hb M N hM hN) <| mul_le_mul_of_nonneg_left (by linarith) <| by positivity
      _ = _ := by ring
  · have hh := four_thirds_le_cross N M hN hM <| le_of_not_ge hNM
    have hs : N+M ^ᵣ (4/3)+(N*M) ^ᵣ (2/3) ≤
        2*(M+N+(M*N) ^ᵣ (2/3)) := by
      rw [mul_comm N M] at hh ⊢
      linarith
    exact le_trans
      (le_of_eq_of_le (sieveNorm_reciprocity M N) <| hb N M hN hM)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hs <| by positivity) <| by rw [mul_comm N M]; ring

end OAI.SevenEighths.CubicSieve
