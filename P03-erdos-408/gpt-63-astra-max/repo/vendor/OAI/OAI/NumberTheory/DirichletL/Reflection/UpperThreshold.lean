module

public import OAI.NumberTheory.DirichletL.Reflection.Surviving
public import OAI.NumberTheory.DirichletL.Reflection.RamifiedWidth

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open InverseKernelSourceUniform
variable {φ : Type*} [Fintype φ]

lemma reciprocal_annulus_normalization (r Qn Qb kn kb : ℝ)
    (hr : 0<r) (hn : 0<Qn) (hb : 0<Qb) (hkn : 0<kn) (hkb : 0<kb) :
    1/(r*Real.sqrt Qn*Qb) = Real.sqrt kn*kb/(r*Real.sqrt (kn*Qn)*(kb*Qb)) := by
  rw [Real.sqrt_mul hkn.le]
  field_simp

theorem physical_scalar_extracted (F : PrimeFamily φ) (jF : φ→ℕ) (e : φ→Fin 3)
    (r Qn Qb kn kb R A : ℝ)
    (hr : 0<r) (hn : 0<Qn) (hb : 0<Qb) (hkn : 0<kn) (hkb : 0<kb) :
    A/(r*Real.sqrt Qn*Qb)*smallScalar R =
      A*Real.sqrt kn*kb*extractedOutsideScalar F jF e r
        (kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1))
        (kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)) R := by
  have hp (v : Fin 3) : 𝒩 (frozenExtracted F jF e v)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr <| frozenExtracted_ne_zero F jF e v
  unfold extractedOutsideScalar
  rw [mul_div_cancel₀ _ <| hp 1,mul_div_cancel₀ _ <| hp 2]
  have h := reciprocal_annulus_normalization r Qn Qb kn kb hr hn hb hkn hkb
  grind

theorem annular_kernel_threshold (Z T tau C r QK QP Qn Qb kn kb D1 D2 : ℝ)
    (hT : 0<T) (htau : 0<tau) (hC : 0<C) (hr : 0<r)
    (hK : 0<QK) (hP : 0<QP) (hn : 0<Qn) (hb : 0<Qb)
    (hkn : 0<kn) (hkb : 0<kb) (h1 : 0<D1) (h2 : 0<D2) :
    Real.logb Z (kn*Qn/D1)+3*Real.logb Z (kb*Qb/D2)+3*Real.logb Z r-
      Real.logb Z (kernelCenter (T/(27*tau^2*C^2)*r^3) QK QP Qn Qb) =
    Real.logb Z (27*tau^2*C^2*QK^2*QP^2*kn*kb^3/(T*D1*D2^3)) := by
  have hR : 0<kernelCenter (T/(27*tau^2*C^2)*r^3) QK QP Qn Qb := by
    unfold kernelCenter
    positivity
  have hv : 0<kn*Qn/D1 := by positivity
  have hl : 0<kb*Qb/D2 := by positivity
  have heq : kn*Qn/D1*(kb*Qb/D2)^3*r^3 /
      kernelCenter (T/(27*tau^2*C^2)*r^3) QK QP Qn Qb =
      27*tau^2*C^2*QK^2*QP^2*kn*kb^3/(T*D1*D2^3) := by
    unfold kernelCenter
    field_simp
  rw [← heq,Real.logb_div (by positivity) hR.ne',
    Real.logb_mul (by positivity) <| pow_ne_zero _ hr.ne',
    Real.logb_mul hv.ne' <| pow_ne_zero _ hl.ne',Real.logb_pow,Real.logb_pow]
  norm_num

end

section
open scoped Classical
open CompletedDyadic CompletedGauss CubicEisenstein
variable {φ : Type*} [Fintype φ] {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (jF : φ→ℕ) (e : φ→Fin 3)

lemma frozenExtracted_eq_ideal (v : Fin 3) :
    frozenExtracted F jF e v = reflectionExtractedDivisor F.ideal jF e v := by
  simp only [frozenExtracted,PrimeFamily.generator_span]

theorem actual_kernel_terminal_threshold
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (m : ℕ) (Z T QK QP Qn Qb kn kb : ℝ)
    (hT : 0<T) (hK : 0<QK) (hP : 0<QP) (hn : 0<Qn) (hb : 0<Qb)
    (hkn : 0<kn) (hkb : 0<kb) :
    Real.logb Z (kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1))+
      3*Real.logb Z (kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2))+
      3*Real.logb Z (ramifiedScale 1 completedRamifiedStep m)-
      Real.logb Z (kernelCenter (actualKernelCoefficient F s m T) QK QP Qn Qb) =
    InverseTerminalWidths.terminalDualWidth Z (Real.logb Z QK) (Real.logb Z QP) (Real.logb Z T)
      F.ideal jF e +
    Real.logb Z (27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*kn*kb^3) := by
  have hr : 0<ramifiedScale 1 completedRamifiedStep m := ramifiedScale_pos _ _
    (by norm_num) (lt_trans zero_lt_one completedRamifiedStep_gt_one) _
  have htau := sourceCuspScale_pos s.index
  have hp (I : EisIdeal) (hI : I≠0) : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hcn := hp ⟮c⟯ <| Ideal.span_singleton_eq_bot.not.mpr hc
  have hfn := hp (∏ i, F.ideal i) <| Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne <| F.ideal i
  have hd (v : Fin 3) := hp (frozenExtracted F jF e v) <| frozenExtracted_ne_zero F jF e v
  have hcc : actualKernelCoefficient F s m T =
      T/(27*sourceCuspScale s.index^2*
        (𝒩 ⟮c⟯*𝒩 (∏ i,F.ideal i))^2)*
      ramifiedScale 1 completedRamifiedStep m^3 := by
    simp only [actualKernelCoefficient,fixedKernelCoefficient,map_one,Nat.cast_one,one_pow,mul_one,map_mul,Nat.cast_mul]
  rw [hcc,annular_kernel_threshold Z T (sourceCuspScale s.index)
    (𝒩 ⟮c⟯*𝒩 (∏ i,F.ideal i))
    _ QK QP Qn Qb kn kb _ _ hT htau (mul_pos hcn hfn) hr hK hP hn hb hkn hkb (hd 1) <| hd 2]
  unfold InverseTerminalWidths.terminalDualWidth InverseTerminalWidths.normWidth
  rw [← frozenExtracted_eq_ideal F jF e 1,← frozenExtracted_eq_ideal F jF e 2]
  have hd1 := hd 1
  have hd2 := hd 2
  simp (disch := positivity) only [Real.logb_div,Real.logb_mul,Real.logb_pow]
  norm_num only [Nat.cast_ofNat]
  ring

end

section
open CompletedDyadic CompletedGauss

lemma fixed_abs_log_threshold (C η : ℝ) (hη : 0<η) :
    ∃ Z₀ : ℝ, 1<Z₀ ∧ ∀ Z : ℝ, Z₀≤Z → |Real.logb Z C|≤η := by
  obtain ⟨Z₀,hZ₀,h⟩ := InverseTerminalWidths.constant_log_error
    (Real.exp |Real.log C|) η (Real.exp_pos _) hη
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ
  simpa only [Real.logb,Real.log_exp,abs_div,abs_of_pos <| Real.log_pos <| lt_of_lt_of_le hZ₀ hZ] using (h Z hZ)

lemma reflectedExponent_threshold_error (O₀ H S₀ B₀ za v ell el Td err η : ℝ)
    (herr : |err|≤η) :
    InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el (Td+err) ≤
      InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el Td+η/2 := by
  have hη := abs_nonneg err |>.trans herr
  have he := abs_le.mp herr |>.1
  have hh : max 0 (Td-v-3*ell-el) ≤ max 0 (Td+err-v-3*ell-el)+η := by
    apply max_le
    · linarith [le_max_left (0:ℝ) (Td+err-v-3*ell-el)]
    · linarith [le_max_right (0:ℝ) (Td+err-v-3*ell-el)]
  unfold InverseTerminalWidths.reflectedExponent
  linarith

theorem literal_threshold_error_uniform (C η : ℝ) (hC : 0<C) (hη : 0<η) :
    ∃ Z₀ : ℝ, 1<Z₀ ∧ ∀ Z : ℝ, Z₀≤Z → ∀ (m : ℕ) (O₀ H S₀ B₀ za v ell Td : ℝ),
    InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell
      (3*Real.logb Z (ramifiedScale 1 completedRamifiedStep m)) (Td+Real.logb Z C) ≤
      InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell
        (InverseTerminalWidths.ramifiedWidth Z m) Td+η/2 := by
  obtain ⟨Z₀,hZ₀,herr⟩ := fixed_abs_log_threshold (C/81) η hη
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ m O₀ H S₀ B₀ za v ell Td
  have hz := lt_of_lt_of_le hZ₀ hZ
  have hid : Td+Real.logb Z C-4*Real.logb Z 3=Td+Real.logb Z (C/81) := by
    rw [Real.logb_div hC.ne' <| by norm_num]
    have hp := Real.logb_pow Z 3 4
    norm_num at hp
    linarith
  have hh := literal_reflectedExponent_le_signed Z hz m O₀ H S₀ B₀ za v ell <| Td+Real.logb Z C
  rw [hid] at hh
  exact hh.trans <| reflectedExponent_threshold_error O₀ H S₀ B₀ za v ell
    (InverseTerminalWidths.ramifiedWidth Z m) Td (Real.logb Z <| C/81) η <| herr Z hZ

end

section
open InverseReflectedNormalization InverseKernelSourceUniform
variable {φ : Type*} [Fintype φ]

theorem physical_scalar_hybrid_shape (F : PrimeFamily φ) (jF : φ→ℕ) (e : φ→Fin 3)
    (Z r Qn Qb kn kb R A C X L ε : ℝ)
    (hZ : 1<Z) (hr : 0<r) (hn : 0<Qn) (hb : 0<Qb) (hkn : 0<kn) (hkb : 0<kb)
    (hR : 0<R) (hC : 0≤C) (hX : 0<X) (hL : 0<L) :
    let U := kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1)
    let B := kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)
    (A/(r*Real.sqrt Qn*Qb)*smallScalar R)^2 * frozenBranchScale F jF e^2 *
      (C*(X*U*B*L)^ε*(X+U*B)*B*(U+L+(U*L) ^ᵣ (2/3))) ≤
      (A*Real.sqrt kn*kb)^2*(6*C)*Z^(
        InverseTerminalWidths.reflectedExponent 0 (Real.logb Z X)
          (InverseTerminalWidths.normWidth Z <| frozenExtracted F jF e 0)
          (InverseTerminalWidths.normWidth Z <| frozenExtracted F jF e 2)
          (Real.logb Z L) (Real.logb Z U) (Real.logb Z B) (3*Real.logb Z r)
          (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R) +
        ε*(Real.logb Z X+Real.logb Z U+Real.logb Z B+Real.logb Z L)) := by
  let U := kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1)
  let B := kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2)
  have hp (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| frozenExtracted_ne_zero F jF e v
  have hU := div_pos (mul_pos hkn hn) <| hp 1
  have hB := div_pos (mul_pos hkb hb) <| hp 2
  have hs := physical_scalar_extracted F jF e r Qn Qb kn kb R A hr hn hb hkn hkb
  have he := extractedOutsideScalar_log_widths F jF e Z r U B R hZ hr hU hB hR
  have hpow (Q : ℝ) (hQ : 0<Q) := Real.rpow_logb (lt_trans zero_lt_one hZ) (ne_of_gt hZ) hQ
  have hh := normalized_hybrid_shape hZ.le (Real.logb Z X) (Real.logb Z U) (Real.logb Z B)
    (3*Real.logb Z r) (InverseTerminalWidths.normWidth Z <| frozenExtracted F jF e 0)
    (InverseTerminalWidths.normWidth Z <| frozenExtracted F jF e 2)
    (Real.logb Z U+3*Real.logb Z B+3*Real.logb Z r-Real.logb Z R) (Real.logb Z L) ε
  rw [hpow X hX,hpow U hU,hpow B hB,hpow L hL,← he] at hh
  have hbnd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC)
    <| sq_nonneg <| A*Real.sqrt kn*kb
  dsimp only
  rw [hs]
  convert hbnd using 1 <;> ring

end
open scoped Classical
open CompletedDyadic CompletedGauss CubicEisenstein
variable {φ : Type*} [Fintype φ] {a c : Eis} {mode : Bool}

theorem actual_kernel_upper_threshold (F : PrimeFamily φ) (jF : φ→ℕ) (e : φ→Fin 3)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (m : ℕ) (Z T QK QP Qn Qb kK kP kn kb : ℝ)
    (hT : 0<T) (hK : 0<QK) (hP : 0<QP) (hn : 0<Qn) (hb : 0<Qb)
    (hkK : 0<kK) (hkP : 0<kP) (hkn : 0<kn) (hkb : 0<kb) :
    Real.logb Z (kn*Qn/Ideal.absNorm (frozenExtracted F jF e 1))+
      3*Real.logb Z (kb*Qb/Ideal.absNorm (frozenExtracted F jF e 2))+
      3*Real.logb Z (ramifiedScale 1 completedRamifiedStep m)-
      Real.logb Z (kernelCenter (actualKernelCoefficient F s m T) QK QP Qn Qb) =
    InverseTerminalWidths.terminalDualWidth Z (Real.logb Z <| kK*QK) (Real.logb Z <| kP*QP) (Real.logb Z T)
      F.ideal jF e +
    Real.logb Z (27*sourceCuspScale s.index^2*𝒩 ⟮c⟯^2*kn*kb^3/(kK^2*kP^2)) := by
  rw [actual_kernel_terminal_threshold F jF e s hc m Z T QK QP Qn Qb kn kb hT hK hP hn hb hkn hkb]
  have hcn : (0:ℝ)<Ideal.absNorm ⟮c⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hc
  have htau := sourceCuspScale_pos s.index
  unfold InverseTerminalWidths.terminalDualWidth
  rw [Real.logb_div (by positivity) <| by positivity,Real.logb_mul hkK.ne' hK.ne',
    Real.logb_mul hkP.ne' hP.ne',Real.logb_mul (pow_ne_zero _ hkK.ne') <| pow_ne_zero _ hkP.ne',
    Real.logb_pow,Real.logb_pow]
  norm_num only [Nat.cast_ofNat]
  ring

end OAI.SevenEighths.InverseReflectedPhase
