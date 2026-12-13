module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorPartition

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorTail
open scoped Classical Topology
open Filter HeckeFamily HeckeDetectorWitnessArithmetic CompletedGauss IdealMobiusDivisorSum
open UniqueFactorizationMonoid

lemma exponential_cubic_bound (x Y : ℝ) (hx : 0 < x) (hY : 0 < Y) :
    x * Real.exp (-x/Y) ≤ 6*Y^3/x^2 := by
  have he := Real.pow_div_factorial_le_exp (x/Y) (show 0 ≤ x/Y by positivity) 3
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at he
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos <| -(x/Y)).le
  rw [show Real.exp (x/Y)*Real.exp (-(x/Y))=1 by rw [←Real.exp_add]; simp] at hh
  have hb : (x/Y)^3*Real.exp (-(x/Y)) ≤ 6 := by nlinarith
  calc
    _ = Y^3/x^2*((x/Y)^3*Real.exp (-(x/Y))) := by
      rw [neg_div]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb <| by positivity
    _ = _ := by ring

lemma divisor_count (I : HeckeIdeal) (hI : I ≠ 0) :
    (idealDivisors I |>.card : ℝ) ≤ 128*𝒩 I := by
  apply DescentFiberCost.finite_ideal_count_real
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  · intro J hJ
    exact ne_zero_of_dvd_ne_zero hI <| mem_idealDivisors hI |>.mp hJ
  · intro J hJ
    exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI)
      <| map_dvd Ideal.absNorm <| mem_idealDivisors hI |>.mp hJ

theorem cutoffCoefficient_bound (V : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hV : ∀ x : ℝ, ‖V x‖ ≤ B) (D : ℝ) (I : HeckeIdeal) :
    ‖cutoffCoefficient V D I‖ ≤ 128*B*𝒩 I := by
  by_cases hI : I = 0
  · simp [cutoffCoefficient,hI]
  rw [cutoffCoefficient,ite_eq_right hI]
  let e := mulFiberDivisorEquiv I hI
  have he : (∑' p : MulFiber I, (moebius p.val.1 : ℂ)*V (𝒩 p.val.1/D)) =
      ∑' J : {J : HeckeIdeal // J ∈ idealDivisors I},
        (moebius J.val : ℂ)*V (𝒩 J.val/D) :=
    e.tsum_eq fun J => (moebius J.val : ℂ)*V (𝒩 J.val/D)
  rw [he,tsum_fintype]
  calc
    _ ≤ ∑ J : {J : HeckeIdeal // J ∈ idealDivisors I},
        ‖(moebius J.val : ℂ)*V (𝒩 J.val/D)‖ := norm_sum_le _ _
    _ ≤ ∑ J : {J : HeckeIdeal // J ∈ idealDivisors I}, B := by
      apply Finset.sum_le_sum
      intro J hJ
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (CubicEisenstein.norm_ideal_moebius_le_one _) |>.trans <| hV _
    _ = (idealDivisors I |>.card : ℝ)*B := by simp
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (divisor_count I hI) hB]

lemma norm_weight_two (I : HeckeIdeal) (hI : I ≠ 0) :
    ‖CubicEisenstein.fullIdealWeight 2 I‖ = 1/𝒩 I^2 := by
  rw [CubicEisenstein.fullIdealWeight,ite_eq_right hI,Complex.cpow_neg,Complex.cpow_ofNat,
    norm_inv,norm_pow,Complex.norm_natCast]
  simp

section
variable (χ : Character)

lemma weighted_norm_le_one (s : ℂ) (hs : 0 ≤ s.re) (I : HeckeIdeal) :
    ‖IdealEuler.weighted (idealCoeff χ) s I‖ ≤ 1 := by
  by_cases hI : I = 0
  · subst I
    norm_num
  have hN : 1 ≤ 𝒩 I := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  change ‖idealCoeff χ I*CubicEisenstein.fullIdealWeight s I‖ ≤ 1
  rw [norm_mul,CubicEisenstein.fullIdealWeight,ite_eq_right hI]
  rw [show (Ideal.absNorm I : ℂ) = (𝒩 I : ℂ) by norm_cast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ)<Ideal.absNorm I)]
  trans (1 : ℝ)*𝒩 I^(-s.re)
  · exact mul_le_mul_of_nonneg_right (idealCoeff_norm_le_one χ I) <| by positivity
  · simpa using Real.rpow_le_one_of_one_le_of_nonpos hN <| neg_nonpos.mpr hs

variable (V : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ x : ℝ, ‖V x‖ ≤ B) (D Y : ℝ) (hY : 0 < Y)
  (s : ℂ) (hs : 0 ≤ s.re)
include hB hV hY hs

theorem exponentialTerm_bound (I : HeckeIdeal) :
    ‖exponentialTerm χ V D s Y I‖ ≤
      768*B*Y^3*‖CubicEisenstein.fullIdealWeight 2 I‖ := by
  by_cases hI : I = 0
  · simp [hI,exponentialTerm,cutoffCoefficient,CubicEisenstein.fullIdealWeight]
  have hN : (0 : ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  rw [exponentialTerm,norm_mul,norm_mul,show ‖Complex.exp <| -(𝒩 I : ℂ)/(Y : ℂ)‖ =
      Real.exp (-𝒩 I/Y) by
    rw [Complex.norm_exp]
    congr 1
    simp,norm_weight_two I hI]
  calc
    _ ≤ 128*B*𝒩 I*Real.exp (-𝒩 I/Y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul (cutoffCoefficient_bound V B hB hV D I)
        (weighted_norm_le_one χ s hs I) (norm_nonneg _) (by positivity) |>.trans_eq <| mul_one _
    _ ≤ 128*B*(6*Y^3/𝒩 I^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exponential_cubic_bound _ Y hN hY) <| by positivity
    _ = _ := by ring

theorem exponentialTerm_summable : Summable <| exponentialTerm χ V D s Y :=
  CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num) |>.mul_left
    (768*B*Y^3) |>.of_norm_bounded <| exponentialTerm_bound χ V B hB hV D Y hY s hs

end

lemma cutoff_defect_bound (V : ℝ → ℂ) (B : ℝ)
    (hV : ∀ x : ℝ, ‖V x‖ ≤ B) (x : ℝ) : ‖1-V x‖ ≤ 1+B :=
  norm_sub_le _ _ |>.trans <| by simpa using add_le_add_left (hV x) 1

section
variable (χ : Character)

def terminalRemainder (V T : ℝ → ℂ) (D Y U : ℝ) (s : ℂ) (I : HeckeIdeal) : ℂ :=
  exponentialTerm χ V D s Y I * (1-V (2*𝒩 I/D)) *
    (1-T (𝒩 I/U))

lemma exponentialTerm_half (V : ℝ → ℂ) (D Y : ℝ)
    (_hY : 0 < Y) (s : ℂ) (I : HeckeIdeal) :
    exponentialTerm χ V D s Y I = exponentialTerm χ V D s (2*Y) I *
      Complex.exp (-(𝒩 I : ℂ)/(2*(Y : ℂ))) := by
  unfold exponentialTerm
  rw [mul_assoc <| cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I,
    ←Complex.exp_add]
  congr 2
  push_cast
  ring

variable (V T : ℝ → ℂ) (B BT : ℝ) (hB : 0 ≤ B) (hBT : 0 ≤ BT) (hV : ∀ x : ℝ, ‖V x‖ ≤ B)
  (hT : ∀ x : ℝ, ‖T x‖ ≤ BT) (hTone : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) (D Y U : ℝ) (hY : 0 < Y)
  (hU : 0 < U) (s : ℂ) (hs : 0 ≤ s.re)
include hB hBT hV hT hTone hY hU hs

theorem terminalRemainder_bound (I : HeckeIdeal) :
    ‖terminalRemainder χ V T D Y U s I‖ ≤
      6144*B*Y^3*(1+B)*(1+BT)*Real.exp (-U/(2*Y))*
        ‖CubicEisenstein.fullIdealWeight 2 I‖ := by
  by_cases hI : 𝒩 I ≤ U
  · rw [terminalRemainder,hTone _ (by positivity) <| div_le_one hU |>.mpr hI]
    simp only [sub_self,mul_zero,norm_zero]
    positivity
  have he : ‖Complex.exp <| -(𝒩 I : ℂ)/(2*(Y : ℂ))‖ ≤
      Real.exp (-U/(2*Y)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hc : (-(𝒩 I : ℂ)/(2*(Y : ℂ))).re =
        -𝒩 I/(2*Y) := by
      rw [show (2 : ℂ)*(Y : ℂ) = ((2*Y : ℝ) : ℂ) by push_cast; rfl,
        ←Complex.ofReal_neg,←Complex.ofReal_div,Complex.ofReal_re]
    rw [hc]
    exact div_le_div_of_nonneg_right (by linarith [lt_of_not_ge hI]) <| by positivity
  rw [terminalRemainder,exponentialTerm_half χ V D Y hY s I]
  simp only [norm_mul]
  have h2 := mul_le_mul (mul_le_mul
    (exponentialTerm_bound χ V B hB hV D (2*Y) (by positivity) s hs I) he
    (norm_nonneg _) <| by positivity) (cutoff_defect_bound V B hV <| 2*𝒩 I/D)
    (norm_nonneg _) <| by positivity
  apply mul_le_mul h2 (cutoff_defect_bound T BT hT <| 𝒩 I/U)
    (norm_nonneg _) (by positivity) |>.trans_eq
  ring

theorem terminalRemainder_summable :
    Summable <| terminalRemainder χ V T D Y U s :=
  CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num) |>.mul_left
    (6144*B*Y^3*(1+B)*(1+BT)*Real.exp (-U/(2*Y))) |>.of_norm_bounded
    <| terminalRemainder_bound χ V T B BT hB hBT hV hT hTone D Y U hY hU s hs

theorem terminalRemainder_tsum_bound :
    ‖∑' I, terminalRemainder χ V T D Y U s I‖ ≤
      6144*B*Y^3*(1+B)*(1+BT)*Real.exp (-U/(2*Y))*
        ∑' I : HeckeIdeal, ‖CubicEisenstein.fullIdealWeight 2 I‖ := by
  have hsum := terminalRemainder_summable χ V T B BT hB hBT hV hT hTone D Y U hY hU s hs
  apply norm_tsum_le_tsum_norm hsum.norm |>.trans
  rw [←tsum_mul_left]
  exact hsum.norm.tsum_le_tsum
    (terminalRemainder_bound χ V T B BT hB hBT hV hT hTone D Y U hY hU s hs)
    <| CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num) |>.mul_left _

end

theorem terminalRemainder_uniform_small (B BT ε : ℝ)
    (hB : 0 ≤ B) (hBT : 0 ≤ BT) (hε : 0 < ε) :
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U → 1 ≤ U →
      ∀ (χ : Character) (V T : ℝ → ℂ),
      (∀ x : ℝ, ‖V x‖ ≤ B) → (∀ x : ℝ, ‖T x‖ ≤ BT) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) →
      ∀ (D : ℝ) (s : ℂ), 0 ≤ s.re →
      ‖∑' I, terminalRemainder χ V T D (U^20) (U^21) s I‖ < ε := by
  let C := 6144*B*(1+B)*(1+BT)*(∑' I : HeckeIdeal, ‖CubicEisenstein.fullIdealWeight 2 I‖)
  have ht : Tendsto (fun U : ℝ => C*(U^60*Real.exp (-U/2))) atTop <| 𝓝 0 := by
    convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 60 (1/2) (by norm_num) |>.const_mul C) using 1
    · ext U
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      congr 2
      ring_nf
    · ring_nf
  obtain ⟨U₀,hU₀⟩ := Filter.eventually_atTop.mp <| tendsto_order.mp ht |>.2 ε hε
  refine ⟨U₀,?_⟩
  intro U hU₀' hU χ V T hV hT hTone D s hs
  have hb := terminalRemainder_tsum_bound χ V T B BT hB hBT hV hT hTone
    D (U^20) (U^21) (by positivity) (by positivity) s hs
  have he : -(U^21)/(2*U^20) = -U/2 := by
    rw [show U^21 = U^20*U by ring]
    field_simp
  have hp : (U^20)^3 = U^60 := by ring
  grind

theorem exponential_sum_tail_unconditional (χ : Character) (V : ℝ → ℂ)
    (B D Y : ℝ) (hB : 0 ≤ B) (hVbound : ∀ x : ℝ, ‖V x‖ ≤ B)
    (hD : 2 ≤ D) (hY : 0 < Y)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ) (hs : 0 ≤ s.re) :
    (∑' I : HeckeIdeal, exponentialTerm χ V D s Y I * (1-V (2*𝒩 I/D))) =
      (∑' I : HeckeIdeal, exponentialTerm χ V D s Y I) - Complex.exp (-1/(Y : ℂ)) :=
  exponential_sum_tail χ V D hD hV hVzero s Y
    <| exponentialTerm_summable χ V B hB hVbound D Y hY s hs

def terminalTerm (χ : Character) (V T : ℝ → ℂ) (D Y U : ℝ) (s : ℂ) (I : HeckeIdeal) : ℂ :=
  exponentialTerm χ V D s Y I * (1-V (2*𝒩 I/D)) *
    T (𝒩 I/U)

private lemma summable_mul_bounded {A : Type*} (f g : A → ℂ)
    (hf : Summable f) (B : ℝ) (hg : ∀ a, ‖g a‖ ≤ B) :
    Summable fun a => f a*g a :=
  hf.norm.mul_right B |>.of_norm_bounded fun a => by
    rw [norm_mul]
    bound

theorem terminal_sum_identity (χ : Character) (V T : ℝ → ℂ)
    (B BT D Y U : ℝ) (hB : 0 ≤ B)
    (hVbound : ∀ x : ℝ, ‖V x‖ ≤ B) (hTbound : ∀ x : ℝ, ‖T x‖ ≤ BT)
    (hD : 2 ≤ D) (hY : 0 < Y)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ) (hs : 0 ≤ s.re) :
    (∑' I : HeckeIdeal, terminalTerm χ V T D Y U s I) =
      (∑' I : HeckeIdeal, exponentialTerm χ V D s Y I) - Complex.exp (-1/(Y : ℂ)) -
        ∑' I : HeckeIdeal, terminalRemainder χ V T D Y U s I := by
  let f := fun I : HeckeIdeal => exponentialTerm χ V D s Y I * (1-V (2*𝒩 I/D))
  have hf : Summable f := summable_mul_bounded _ _
    (exponentialTerm_summable χ V B hB hVbound D Y hY s hs) (1+B)
    fun I => cutoff_defect_bound V B hVbound _
  have hr : Summable <| terminalRemainder χ V T D Y U s :=
    summable_mul_bounded f _ hf (1+BT) fun I => cutoff_defect_bound T BT hTbound _
  rw [show terminalTerm χ V T D Y U s = fun I => f I-terminalRemainder χ V T D Y U s I by
    funext I
    dsimp [f,terminalTerm,terminalRemainder]
    ring,hf.tsum_sub hr,
    show (∑' I, f I) = (∑' I, exponentialTerm χ V D s Y I)-Complex.exp (-1/(Y : ℂ)) from
    exponential_sum_tail_unconditional χ V B D Y hB hVbound hD hY hV hVzero s hs]

end OAI.SevenEighths.HeckeDetectorTail

namespace OAI.SevenEighths.HeckeDetectorFinite
open scoped Classical
open HeckeFamily HeckeDetectorWitnessArithmetic HeckeDetectorTail HeckeDetectorPartition
open CompletedGauss ConcretePrimeRowBridge

def pairSet (U : ℝ) : Finset (HeckeIdeal × HeckeIdeal) :=
  (idealsUpTo ⌈2*U⌉₊) ×ˢ (idealsUpTo ⌈2*U⌉₊)

variable (χ : Character) (V T : ℝ → ℂ) (D Y U : ℝ)

section
variable (s : ℂ) (J : HeckeIdeal)

lemma pairCoefficient_zero_left :
    pairCoefficient χ V T D Y U s (0,J) = 0 := by
  simp only [pairCoefficient,zero_mul,map_zero,mul_zero]

lemma pairCoefficient_zero_right :
    pairCoefficient χ V T D Y U s (J,0) = 0 := by
  simp only [pairCoefficient,mul_zero,map_zero,zero_mul]

end

theorem pairCoefficient_support
    (hU : 0 < U) (hT : ∀ x : ℝ, 2 ≤ x → T x = 0) (s : ℂ)
    (p : HeckeIdeal × HeckeIdeal) (hp : p ∉ pairSet U) :
    pairCoefficient χ V T D Y U s p = 0 := by
  by_cases h1 : p.1 = 0
  · change pairCoefficient χ V T D Y U s (p.1,p.2) = 0
    rw [h1]
    apply pairCoefficient_zero_left
  by_cases h2 : p.2 = 0
  · change pairCoefficient χ V T D Y U s (p.1,p.2) = 0
    rw [h2]
    apply pairCoefficient_zero_right
  have hnpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| mul_ne_zero h1 h2
  have hnorm : 2*U ≤ 𝒩 (p.1*p.2) := by
    by_contra h
    have hb : Ideal.absNorm (p.1*p.2) ≤ ⌈2*U⌉₊ := by
      exact_mod_cast (le_trans (lt_of_not_ge h).le <| Nat.le_ceil <| 2*U)
    have hh1 : Ideal.absNorm p.1 ≤ Ideal.absNorm (p.1*p.2) :=
      Nat.le_of_dvd hnpos <| map_dvd Ideal.absNorm <| dvd_mul_right p.1 p.2
    have hh2 : Ideal.absNorm p.2 ≤ Ideal.absNorm (p.1*p.2) :=
      Nat.le_of_dvd hnpos <| map_dvd Ideal.absNorm <| dvd_mul_left p.2 p.1
    apply hp
    exact Finset.mem_product.mpr
      ⟨mem_idealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr h1,hh1.trans hb⟩,
       mem_idealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr h2,hh2.trans hb⟩⟩
  simp only [pairCoefficient,hT (𝒩 (p.1*p.2)/U) <| le_div_iff₀ hU |>.mpr hnorm,mul_zero]

theorem pair_fiber (s : ℂ) (I : HeckeIdeal) :
    (∑' p : MulFiber I, pairCoefficient χ V T D Y U s p.val) =
      terminalTerm χ V T D Y U s I := by
  have h := weighted_fiber χ V D s I
  unfold terminalTerm exponentialTerm
  rw [←h,←tsum_mul_right,←tsum_mul_right,←tsum_mul_right]
  apply tsum_congr
  intro p
  simp only [pairCoefficient,p.property]

theorem terminal_sum_eq_pair_sum
    (hU : 0 < U) (hT : ∀ x : ℝ, 2 ≤ x → T x = 0) (s : ℂ) :
    (∑' I : HeckeIdeal, terminalTerm χ V T D Y U s I) =
      ∑ p ∈ pairSet U, pairCoefficient χ V T D Y U s p := by
  have hsum := summable_of_hasFiniteSupport (by
    apply pairSet U |>.finite_toSet.subset
    intro p hp
    by_contra hn
    exact hp <| pairCoefficient_support χ V T D Y U hU hT s p hn) |>.hasSum.tsum_fiberwise
    fun p : HeckeIdeal × HeckeIdeal => p.1*p.2
  change HasSum (∑' p : MulFiber ·, pairCoefficient χ V T D Y U s p.val)
    (∑' p, pairCoefficient χ V T D Y U s p) at hsum
  simp_rw [pair_fiber] at hsum
  rw [hsum.tsum_eq]
  exact tsum_eq_sum <| pairCoefficient_support χ V T D Y U hU hT s

def dyadicBlock (s : ℂ) (j k : ℕ) : ℂ :=
  ∑ p ∈ pairSet U, pairCoefficient χ V T D Y U s p *
    DyadicTransfer.annularCutoff V (𝒩 p.1/(2 : ℝ)^j) *
    DyadicTransfer.annularCutoff V (𝒩 p.2/(2 : ℝ)^k)

section
variable (hU : 0 < U) (hT : ∀ x : ℝ, 2 ≤ x → T x = 0) (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
  (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ)
include hU hT hV hVzero

theorem terminal_sum_eq_dyadic :
    (∑' I : HeckeIdeal, terminalTerm χ V T D Y U s I) =
      ∑ j ∈ Finset.range <| length (⌈2*U⌉₊ : ℝ)+1,
        ∑ k ∈ Finset.range <| length (⌈2*U⌉₊ : ℝ)+1, dyadicBlock χ V T D Y U s j k := by
  have hX := lt_of_lt_of_le (by positivity) <| Nat.le_ceil <| 2*U
  rw [terminal_sum_eq_pair_sum χ V T D Y U hU hT s]
  apply actual_pair_reassembly χ V T hV hVzero D Y U _ _ hX hX s
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  obtain ⟨hp1,hp1b⟩ := mem_idealsUpTo.mp h1
  obtain ⟨hp2,hp2b⟩ := mem_idealsUpTo.mp h2
  exact ⟨Ideal.absNorm_eq_zero_iff.not.mp <| by omega,
    Ideal.absNorm_eq_zero_iff.not.mp <| by omega,by exact_mod_cast hp1b,by exact_mod_cast hp2b⟩

theorem exists_dyadic_block (c : ℝ)
    (hc : c ≤ ‖∑' I : HeckeIdeal, terminalTerm χ V T D Y U s I‖) :
    ∃ j ∈ Finset.range <| length (⌈2*U⌉₊ : ℝ)+1,
      ∃ k ∈ Finset.range <| length (⌈2*U⌉₊ : ℝ)+1,
        c ≤ ((length (⌈2*U⌉₊ : ℝ)+1 : ℕ) : ℝ)^2*‖dyadicBlock χ V T D Y U s j k‖ := by
  rw [terminal_sum_eq_dyadic χ V T D Y U hU hT hV hVzero s] at hc
  obtain ⟨j,hj,k,hk,hb⟩ := exists_large_pair (length (⌈2*U⌉₊ : ℝ))
    (length (⌈2*U⌉₊ : ℝ)) <| dyadicBlock χ V T D Y U s
  grind

end

theorem nonzero_block_scale_bounds (hD : 0 < D) (hU : 0 < U)
    (hT : ∀ x : ℝ, 2 ≤ x → T x = 0)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ) (j k : ℕ)
    (hb : dyadicBlock χ V T D Y U s j k ≠ 0) :
    (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧
      (2 : ℝ)^j*(2 : ℝ)^k < 8*U := by
  obtain ⟨p,hp,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hk := mul_ne_zero_iff.mp hne |>.2
  have hj := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 |>.2
  have hc := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 |>.1
  simp only [pairCoefficient,ne_eq,mul_eq_zero,not_or] at hc
  obtain ⟨⟨⟨⟨⟨hmu,hfirst⟩,hweight⟩,hexp⟩,hproduct⟩,hterminal⟩ := hc
  apply pair_scale_bounds V T hV hVzero hT
    (Ideal.absNorm p.1) (Ideal.absNorm p.2) D U (by positivity) (by positivity)
    hD hU j k hj hk hfirst
  · simpa using hproduct
  · simpa using hterminal

end OAI.SevenEighths.HeckeDetectorFinite
