module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorWitnessArithmetic

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Topology

namespace SevenEighths.HeckeDetectorTail

open HeckeFamily HeckeDetectorWitnessArithmetic CompletedGauss IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O" => HeckeFamily.O

section
variable (χ : Character)

lemma weighted_norm_le_one (s) (hs : 0 ≤ s.re) (I : Ideal O) :
    ‖IdealEuler.weighted (idealCoeff χ) s I‖ ≤ 1 := by
  by_cases hI : I = 0
  · subst I
    rw [map_zero, norm_zero]
    norm_num
  have hN : 1 ≤ (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  change ‖idealCoeff χ I*CubicEisenstein.fullIdealWeight s I‖ ≤ 1
  rw [norm_mul,CubicEisenstein.fullIdealWeight,ite_eq_right hI]
  have hc : (Ideal.absNorm I : ℂ) = ((Ideal.absNorm I : ℝ) : ℂ) := by norm_cast
  rw [hc,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ)<Ideal.absNorm I)]
  calc
    _ ≤ 1*(Ideal.absNorm I : ℝ)^(-s.re) := by
      exact mul_le_mul_of_nonneg_right (idealCoeff_norm_le_one χ I) (by positivity)
    _ ≤ 1 := by
      simpa using Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hs)

section
variable (V : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hV : ∀ x : ℝ, ‖V x‖ ≤ B) (D Y : ℝ) (hY : 0 < Y) (s : ℂ) (hs : 0 ≤ s.re)
include B hB hV hY hs

theorem exponentialTerm_bound (I) :
    ‖exponentialTerm χ V D s Y I‖ ≤
      768*B*Y^3 *‖CubicEisenstein.fullIdealWeight 2 I‖ := by
  by_cases hI : I = 0
  · simp [hI,exponentialTerm,cutoffCoefficient,CubicEisenstein.fullIdealWeight]
  rw [exponentialTerm,norm_mul,norm_mul,show ‖Complex.exp (-(Ideal.absNorm I : ℝ)/Y)‖ = Real.exp (- Ideal.absNorm I /Y) by
      rw [Complex.norm_exp]
      congr 1
      simp, show ‖CubicEisenstein.fullIdealWeight 2 I‖ = 1/(Ideal.absNorm I : ℝ)^2 by
          rw [CubicEisenstein.fullIdealWeight,ite_eq_right hI,Complex.cpow_neg,Complex.cpow_ofNat,
            norm_inv,norm_pow,Complex.norm_natCast]
          simp]
  calc
    _ ≤ 128*B* Ideal.absNorm I *Real.exp (- Ideal.absNorm I /Y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (mul_le_mul (by
          by_cases hI : I = 0
          · simp [cutoffCoefficient,hI]
          rw [cutoffCoefficient,ite_eq_right hI]
          let e := mulFiberDivisorEquiv I hI
          rw [show ∑' p : MulFiber I, moebius p.val.1 *V (Ideal.absNorm p.val.1 /D) = ∑' J : {J : Ideal O // J ∈ idealDivisors I}, moebius J.val *V (Ideal.absNorm J.val /D) from e.tsum_eq (fun J => moebius J.val *V (Ideal.absNorm J.val /D)),tsum_fintype]
          calc
            _ ≤ _ := norm_sum_le _ _
            _ ≤ ∑ J : {J : Ideal O // J ∈ idealDivisors I}, B := by
              apply Finset.sum_le_sum
              intro J hJ
              rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (CubicEisenstein.norm_ideal_moebius_le_one _)).trans (hV _)
            _ = (idealDivisors I).card *B := by simp
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show ((idealDivisors I).card : ℝ) ≤ 128*(Ideal.absNorm I : ℝ) by
                apply DescentFiberCost.finite_ideal_count_real
                · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
                · intro J hJ
                  exact ne_zero_of_dvd_ne_zero hI ((mem_idealDivisors hI).mp hJ)
                · intro J hJ
                  exact_mod_cast Nat.le_of_dvd
                    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
                    (map_dvd Ideal.absNorm ((mem_idealDivisors hI).mp hJ))) hB])
        (weighted_norm_le_one χ s hs I) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ ≤ 128*B *(6*Y^3/(Ideal.absNorm I : ℝ)^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
          have he := Real.pow_div_factorial_le_exp (↑(Ideal.absNorm I) /Y) (by positivity) 3
          have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(↑(Ideal.absNorm I) /Y))).le
          rw [show Real.exp (↑(Ideal.absNorm I) /Y)*Real.exp (-(↑(Ideal.absNorm I) /Y))=1 by
              rw [←Real.exp_add]
              simp] at hh
          calc
            _ = Y^3/ ↑(Ideal.absNorm I) ^2 *((↑(Ideal.absNorm I) /Y)^3*Real.exp (-(↑(Ideal.absNorm I) /Y))) := by
              grind
            _ ≤ _ := mul_le_mul_of_nonneg_left (show (↑(Ideal.absNorm I) /Y)^3*Real.exp (-(↑(Ideal.absNorm I) /Y)) ≤ 6 by nlinarith) (by positivity)
            _ = _ := by ring) (by positivity)
    _ = _ := by ring

theorem exponentialTerm_summable : Summable (exponentialTerm χ V D s Y) :=
  ((CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num)).mul_left
    (768*B*Y^3)).of_norm_bounded (exponentialTerm_bound χ V B hB hV D Y hY s hs)

end

end

lemma cutoff_defect_bound (V : ℝ → ℂ) (B)
    (hV : ∀ x : ℝ, ‖V x‖ ≤ B) (x) : ‖1-V x‖ ≤ 1+B :=
  (norm_sub_le _ _).trans (by simpa using add_le_add_left (hV x) 1)

section
variable (χ : Character) (V T : ℝ → ℂ)

def terminalRemainder (D Y U) (s) (I)  :=
  exponentialTerm χ V D s Y I * (1-V (2* Ideal.absNorm I /D)) *
    (1-T (Ideal.absNorm I /U))

theorem terminalRemainder_bound (B BT)
    (hB : 0 ≤ B) (hBT : 0 ≤ BT)
    (hV : ∀ x, ‖V x‖ ≤ B) (hT : ∀ x, ‖T x‖ ≤ BT)
    (hTone : ∀ x, 0 ≤ x → x ≤ 1 → T x = 1)
    (D Y U) (hY : 0 < Y) (hU : 0 < U) (s) (hs : 0 ≤ s.re)
    (I) :
    ‖terminalRemainder χ V T D Y U s I‖ ≤
      6144*B*Y^3*(1+B)*(1+BT)*Real.exp (-U/(2*Y)) *
        ‖CubicEisenstein.fullIdealWeight 2 I‖ := by
  by_cases hI : (Ideal.absNorm I : ℝ) ≤ U
  · rw [terminalRemainder,hTone _ (by positivity) ((div_le_one hU).mpr hI)]
    simp only [sub_self,mul_zero,norm_zero]
    positivity
  rw [terminalRemainder, show exponentialTerm χ V D s Y I = exponentialTerm χ V D s (2*Y) I * Complex.exp (-((Ideal.absNorm I : ℝ) : ℂ)/(2*(Y : ℂ))) by
      unfold exponentialTerm
      rw [mul_assoc (cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I),
        ←Complex.exp_add]
      congr 2
      push_cast
      ring]
  simp only [norm_mul]
  have h1 := mul_le_mul
    (exponentialTerm_bound χ V B hB hV D (2*Y) (by positivity) s hs I) (show ‖Complex.exp (-((Ideal.absNorm I : ℝ) : ℂ)/(2*(Y : ℂ)))‖ ≤ Real.exp (-U/(2*Y)) by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        rw [show (-((Ideal.absNorm I : ℝ) : ℂ)/(2*(Y : ℂ))).re = -(Ideal.absNorm I : ℝ)/(2*Y) by
            rw [show (2 : ℂ)*(Y : ℂ) = ((2*Y : ℝ) : ℂ) by push_cast; rfl,
              ←Complex.ofReal_neg,←Complex.ofReal_div,Complex.ofReal_re]]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    (norm_nonneg _) (by positivity)
  apply (mul_le_mul (mul_le_mul h1 (cutoff_defect_bound V B hV (2*(Ideal.absNorm I : ℝ)/D))
            (norm_nonneg _) (by positivity)) (cutoff_defect_bound T BT hT ((Ideal.absNorm I : ℝ)/U))
        (norm_nonneg _) (by positivity)).trans_eq
  ring

end

theorem terminalRemainder_uniform_small (B BT ε)
    (hB : 0 ≤ B) (hBT : 0 ≤ BT) (hε : 0 < ε) :
    ∃ U₀, ∀ U, U₀ ≤ U → 1 ≤ U →
      ∀ χ V T,
      (∀ x, ‖V x‖ ≤ B) → (∀ x, ‖T x‖ ≤ BT) →
      (∀ x, 0 ≤ x → x ≤ 1 → T x = 1) →
      ∀ D s, 0 ≤ s.re →
      ‖∑' I, terminalRemainder χ V T D (U^20) (U^21) s I‖ < ε := by
  let C : ℝ := 6144*B*(1+B)*(1+BT)* ∑' I : Ideal O, ‖CubicEisenstein.fullIdealWeight 2 I‖
  obtain ⟨U₀,hU₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp (show Tendsto (fun U : ℝ => C*(U^60*Real.exp (-U/2))) atTop (𝓝 0) by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 60 (1/2) (by norm_num)).const_mul C
      convert h using 1
      · ext U
        rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
        congr 2
        ring_nf
      · ring_nf)).2 ε hε)
  refine ⟨U₀,?_⟩
  intro U hU₀' hU χ V T hV hT hTone D s hs
  have hUpos : 0 < U := by linarith
  have hb := show ‖∑' I, terminalRemainder χ V T D (U^20) (U^21) s I‖ ≤ 6144*B*(U^20)^3*(1+B)*(1+BT)*Real.exp (- U^21 /(2* U^20)) * ∑' I : Ideal O, ‖CubicEisenstein.fullIdealWeight 2 I‖ by
      have hY : 0 < U^20 := (by positivity)
      have hU : 0 < U^21 := (by positivity)
      have hsum := ((CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num)).mul_left
          (6144*B*(U^20)^3*(1+B)*(1+BT)*Real.exp (- U^21 /(2* U^20)))).of_norm_bounded
          (terminalRemainder_bound χ V T B BT hB hBT hV hT hTone D (U^20) (U^21) hY hU s hs)
      apply (norm_tsum_le_tsum_norm hsum.norm).trans
      rw [←tsum_mul_left]
      exact hsum.norm.tsum_le_tsum
        (terminalRemainder_bound χ V T B BT hB hBT hV hT hTone D (U^20) (U^21) hY hU s hs)
        ((CubicEisenstein.fullIdealWeight_summable_norm 2 (by norm_num)).mul_left _)
  grind

section
variable (χ : Character) (V : ℝ → ℂ)

theorem exponential_sum_tail_unconditional
    (B D Y) (hB : 0 ≤ B) (hVbound : ∀ x, ‖V x‖ ≤ B)
    (hD : 2 ≤ D) (hY : 0 < Y)
    (hV : ∀ x, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x, 2 ≤ x → V x = 0) (s) (hs : 0 ≤ s.re) :
    ∑' I : Ideal O, exponentialTerm χ V D s Y I * (1-V (2* Ideal.absNorm I /D)) =
      ∑' I : Ideal O, exponentialTerm χ V D s Y I - Complex.exp (-1/ Y) :=
  by
      simp_rw [exponentialTerm_tail χ V D hD hV hVzero s Y]
      rw [(exponentialTerm_summable χ V B hB hVbound D Y hY s hs).tsum_sub ((hasSum_ite_eq 1 (Complex.exp (-1 / Y))).summable)]
      simp

def terminalTerm (T : ℝ → ℂ) (D Y U) (s) (I)  :=
  exponentialTerm χ V D s Y I * (1-V (2* Ideal.absNorm I /D)) *
    T (Ideal.absNorm I /U)

end

private lemma summable_mul_bounded {A } (f g : A → ℂ)
    (hf : Summable f) (B) (hg : ∀ a, ‖g a‖ ≤ B) :
    Summable (fun a => f a*g a) :=
  (hf.norm.mul_right B).of_norm_bounded (fun a => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg a) (norm_nonneg _))

theorem terminal_sum_identity (χ) (V T)
    (B BT D Y U) (hB : 0 ≤ B)
    (hVbound : ∀ x, ‖V x‖ ≤ B) (hTbound : ∀ x, ‖T x‖ ≤ BT)
    (hD : 2 ≤ D) (hY : 0 < Y)
    (hV : ∀ x, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x, 2 ≤ x → V x = 0) (s) (hs : 0 ≤ s.re) :
    ∑' I : Ideal O, terminalTerm χ V T D Y U s I =
      ∑' I : Ideal O, exponentialTerm χ V D s Y I - Complex.exp (-1/ Y) -
        ∑' I : Ideal O, terminalRemainder χ V T D Y U s I := by
  let f := fun I : Ideal O => exponentialTerm χ V D s Y I * (1-V (2*(Ideal.absNorm I : ℝ)/D))
  have hf : Summable f := summable_mul_bounded _ _
    (exponentialTerm_summable χ V B hB hVbound D Y hY s hs) (1+B)
    (fun I => cutoff_defect_bound V B hVbound _)
  have hi : terminalTerm χ V T D Y U s = fun I => f I-terminalRemainder χ V T D Y U s I := by
    funext I
    dsimp [f,terminalTerm,terminalRemainder]
    ring
  rw [hi,hf.tsum_sub (show Summable (terminalRemainder χ V T D Y U s) from summable_mul_bounded f _ hf (1+BT) (fun I => cutoff_defect_bound T BT hTbound _))]
  grind [exponential_sum_tail_unconditional]
