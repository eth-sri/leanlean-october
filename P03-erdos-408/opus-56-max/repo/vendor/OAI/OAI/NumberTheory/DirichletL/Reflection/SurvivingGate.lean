module

public import OAI.NumberTheory.DirichletL.Reflection.RetainedWidth
public import OAI.NumberTheory.DirichletL.Reflection.ShellDomains
public import OAI.NumberTheory.DirichletL.Reflection.Surviving

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein

noncomputable section

universe u

variable {a c : Eis} {mode : Bool}

theorem actual_surviving_retained_gates
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0)
    (kK kP η) (hkK : 0<kK) (hkP : 0<kP) (hη : 0<η) :
    ∃ Z₀ : ℝ, 1<Z₀ ∧ ∀ {φ : Type u} [Fintype φ],
    ∀ (F : PrimeFamily φ), Pairwise (Function.onFun IsCoprime F.ideal) →
    ∀ (jF : φ→ℕ) (A : Ideal Eis→Ideal Eis→ℂ) (e : φ→Fin 3)
      (Z X QK QP δ : ℝ) (i : ℕ×ℕ×ℕ),
      Z₀≤Z → 0<X → 0<QK → 0<QP →
      i∈retainedDyads (familyRawScale F s X QK QP) (16*Z^δ) →
      e∈survivingFrozenBranches F jF A (reflectedNDyad i.2.2) (reflectedBDyad i.2.1) →
      let v := Real.logb Z (2 ^i.2.2 /Ideal.absNorm (frozenExtracted F jF e 1))
      let ell := Real.logb Z (2 ^i.2.1 /Ideal.absNorm (frozenExtracted F jF e 2))
      0≤v ∧ 0≤ell ∧ -η≤InverseTerminalWidths.ramifiedWidth Z i.1 ∧
      v+3*ell+InverseTerminalWidths.ramifiedWidth Z i.1≤
        InverseTerminalWidths.terminalDualWidth Z (Real.logb Z (kK*QK)) (Real.logb Z (kP*QP)) (Real.logb Z X)
          F.ideal jF e+δ+η := by
  obtain ⟨Z₁,hZ₁,hwidth⟩ := show ∃ Z₀ : ℝ, 1<Z₀ ∧ ∀ {φ : Type u} [Fintype φ], ∀ (F : PrimeFamily φ) (jF : φ→ℕ) (e : φ→Fin 3) (Z X QK QP δ : ℝ) (i : ℕ×ℕ×ℕ), Z₀≤Z → 0<X → 0<QK → 0<QP → i∈retainedDyads (familyRawScale F s X QK QP) (16*Z^δ) → Real.logb Z (1* (2:ℝ)^i.2.2 /Ideal.absNorm (frozenExtracted F jF e 1))+ 3*Real.logb Z (1* (2:ℝ)^i.2.1 /Ideal.absNorm (frozenExtracted F jF e 2))+ InverseTerminalWidths.ramifiedWidth Z i.1 ≤ InverseTerminalWidths.terminalDualWidth Z (Real.logb Z (kK*QK)) (Real.logb Z (kP*QP)) (Real.logb Z X) F.ideal jF e + δ+η by
      let Cf := 27* sourceCuspScale s.index ^2* Ideal.absNorm (Ideal.span {c}) ^2*1*1^3/(kK^2*kP^2)
      have hcn : 0<Ideal.absNorm (Ideal.span {c}) := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hc))
      have htau := sourceCuspScale_pos s.index
      obtain ⟨Z₀,hZ₀,hlog⟩ := InverseTerminalWidths.constant_log_error (16*Cf) η (by positivity) hη
      refine ⟨Z₀,hZ₀,?_⟩
      intro φ _ F jF e Z X QK QP δ i hZ hX hQK hQP hi
      have hz := lt_of_lt_of_le hZ₀ hZ
      have hret := (mem_retainedDyads _ _ (familyRawScale_pos F s hc X QK QP hX hQK hQP) i).mp hi
      rw [family_center_eq_kernel] at hret
      have hrl := Real.logb_le_logb_of_le hz (by
          have hcoef := actualKernelCoefficient_pos F s hc i.1 X hX
          unfold kernelCenter
          positivity) hret
      rw [Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hz) δ).ne',
        Real.logb_rpow (lt_trans zero_lt_one hz) (ne_of_gt hz)] at hrl
      have he := actual_kernel_upper_threshold F jF e s hc i.1 Z X QK QP
        (2^i.2.2) (2^i.2.1) kK kP 1 1 hX hQK hQP (by positivity) (by positivity) hkK hkP (by norm_num) (by norm_num)
      rw [literal_ramified_width_offset] at he
      have hl : Real.logb Z 16+Real.logb Z Cf≤η := by
        rw [←Real.logb_mul (by norm_num) (show 0<Cf by positivity).ne']
        exact hlog Z hZ
      have hoff : 0≤4*Real.logb Z 3 := mul_nonneg (by norm_num) (Real.logb_nonneg hz (by norm_num))
      grind
  obtain ⟨Z₂,hZ₂,hram⟩ := InverseTerminalWidths.ramified_width_threshold η hη
  refine ⟨max Z₁ Z₂,lt_of_lt_of_le hZ₁ (le_max_left _ _),?_⟩
  intro φ _ F hF jF A e Z X QK QP δ i hZ hX hQK hQP hi he
  have hz1 := (le_max_left Z₁ Z₂).trans hZ
  have hz := lt_of_lt_of_le hZ₁ hz1
  have hnorm := surviving_forced_norms F hF jF A (reflectedNDyad i.2.2) (reflectedBDyad i.2.1)
    (2^i.2.2) (2^i.2.1)
    (fun n hn => ⟨(reflectedNDyad_bounds _ n hn).1.2,(reflectedNDyad_bounds _ n hn).2.2⟩)
    (fun b hb => ⟨(reflectedBDyad_bounds _ b hb).1,(reflectedBDyad_bounds _ b hb).2.2⟩) e he
  have hp (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v))
  refine ⟨Real.logb_nonneg hz ((one_le_div (hp 1)).mpr hnorm.1),
    Real.logb_nonneg hz ((one_le_div (hp 2)).mpr hnorm.2),hram Z ((le_max_right Z₁ Z₂).trans hZ) i.1,?_⟩
  simpa  using hwidth F jF e Z X QK QP δ i hz1 hX hQK hQP hi
