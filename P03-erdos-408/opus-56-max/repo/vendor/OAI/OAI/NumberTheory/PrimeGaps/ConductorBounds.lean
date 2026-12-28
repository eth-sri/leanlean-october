module

public import OAI.NumberTheory.PrimeGaps.DyadicMeans
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace OAI.LargePrimeGaps

open Filter Set

open scoped Classical

theorem conductor_doubling_error_le (Q X T k D : ℕ) (hD : 1 ≤ D)
    (hQ : 2*D ≤ Q) (hk : X+1 ≤ 2^k) :
    ∑ d∈Finset.Ioc D (2*D),primitiveErrorMass (X:ℝ) d/(d.totient:ℝ) ≤
      highConductorBlockBound Q X T D k := by
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : ((2*D:ℕ):ℝ)^2 ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) := by
    nlinarith
  apply (mul_le_mul_iff_right₀ (show 0 < (D:ℝ) by positivity)).mp
  convert (conductor_interval_error_le_vaughan (2*D) X T k D hD hk).trans
        (add_le_add (show ((2*D:ℕ):ℝ)^2 *vaughanShortBound (2*D) X T ≤ (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T) by
            calc
              _ ≤ ((2*D:ℕ):ℝ)^2 *vaughanShortBound Q X T :=
                mul_le_mul_of_nonneg_left (vaughanShortBound_mono hQ X T) (sq_nonneg _)
              _ ≤ ((2*D:ℕ):ℝ)*(Q:ℝ) *vaughanShortBound Q X T :=
                mul_le_mul_of_nonneg_right hsq (vaughanShortBound_nonneg _ _ _)
              _ = _ := by push_cast; ring) (by
          convert mul_le_mul_of_nonneg_left (show vaughanBilinearBound (2*D) X T ≤ (D:ℝ)* (4*(X:ℝ)/(D:ℝ)+16*Real.sqrt (conductorHarmonicBound Q)*(X:ℝ)/Real.sqrt (T+1:ℕ)+ 4*(Q:ℝ)*conductorHarmonicBound Q*Real.sqrt X) by
              let H:=conductorHarmonicBound Q
              have hH : 0 ≤ H := (conductorHarmonicBound_pos Q).le
              have hDr : 0 < (D:ℝ) := by positivity
              have hz : (2*D:ℕ)^2* harmonic ((2*D)^2) ≤ (2*D:ℕ)^2*H :=
                mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log _).trans
                    (add_le_add le_rfl (log_nat_monotone (Nat.pow_le_pow_left hQ 2)))) (sq_nonneg _)
              unfold vaughanBilinearBound
              calc
                _ ≤ _ :=
                  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by
                      apply (Real.sqrt_le_sqrt hz).trans_eq
                      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]) (by positivity)))
                    (mul_le_mul_of_nonneg_right hz (by positivity))
                _ ≤ _ := add_le_add le_rfl (show (2*D:ℕ)^2*H *(2*Real.sqrt X) ≤ (D:ℝ)*(4*Q*H*Real.sqrt X) by
                        calc
                          _ = 2*(D:ℝ) *(4*(D:ℝ)*H*Real.sqrt X) := by push_cast; ring
                          _ ≤ _ :=
                            mul_le_mul_of_nonneg_right (show 2*(D:ℝ) ≤ Q by exact_mod_cast hQ) (by positivity)
                          _ = _ := by ring)
                _ = _ := by
                  grind) (show 0 ≤ (k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ) by positivity) using 1
          ring)) using 1
  unfold highConductorBlockBound
  ring

theorem sum_Ioc_dyadic {A } [AddCommMonoid A] (F : ℕ→A) (r n) :
    ∑ d∈Finset.Ioc (2^r) (2^(r+n)),F d =
      ∑ j∈Finset.range n,∑ d∈Finset.Ioc (2^(r+j)) (2^(r+j+1)),F d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    exact (Finset.sum_Ioc_consecutive F (pow_le_pow_right₀ (by omega) (by omega))
      (pow_le_pow_right₀ (by omega) (by omega))).symm

def SiegelWalfisz  :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → d ≤ Real.log x ^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x* Real.log x ^(-A)

section
variable {x M : ℝ} (hM : 0 ≤ M)
include hM

theorem primitiveErrorMass_div_le {d } (hd : 0 < d)
    (h : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    primitiveErrorMass x d/ d.totient ≤ M := by
  classical
  let : NeZero d := ⟨by omega⟩
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd)).mpr
  calc
    _ ≤ _ := by
      exact Finset.sum_le_sum (fun χ hχ => h χ (Finset.mem_filter.mp hχ).2)
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hM)
    _ = _ := by simp [by
        simpa  using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d, mul_comm]

theorem small_conductor_mass_le (R)
    (h : ∀ d : ℕ, 0 < d → d ≤ R → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ‖primeCharacterError x χ‖ ≤ M) :
    ∑ d ∈ Finset.Icc 1 R, primitiveErrorMass x d/ d.totient ≤ R *M := by
  calc
    _ ≤ ∑ _d ∈ Finset.Icc 1 R, M := by
      apply Finset.sum_le_sum
      grind [primitiveErrorMass_div_le]
    _ = _ := by simp

end

noncomputable def dyadicExponent (x : ℝ)  := Nat.log 2 ⌊x⌋₊+1

theorem dyadicExponent_mono : Monotone dyadicExponent := by
  intro x y hxy
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hxy)) 1

theorem dyadicUpper_bounds {x } (hx : 1 ≤ x) :
    x < (2^ dyadicExponent x :ℕ) ∧ (2^ dyadicExponent x :ℕ) ≤ 2*x := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hlo
  · unfold dyadicExponent
    rw [pow_succ]
    push_cast
    have hh : (2^ Nat.log 2 ⌊x⌋₊ :ℕ) ≤ x :=
      (by exact_mod_cast hup : ((2^ Nat.log 2 ⌊x⌋₊ :ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le (by linarith))
    grind

section
variable {X : ℕ} (hX : 2 ≤ X)
include hX

theorem log_add_one_le_twice :
    Real.log (X+1:ℕ) ≤ 2*Real.log X := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ Real.log (X^2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
    _ = _ := by simp

theorem vaughanBinaryExponent_bounds (hL : 1 ≤ Real.log X) :
    X+1 ≤ 2^ dyadicExponent (X+1:ℕ) ∧
      dyadicExponent (X+1:ℕ) ≤ 6*Real.log X := by
  constructor
  · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by simp)).1.le
  · rw [dyadicExponent, Nat.floor_natCast]
    push_cast
    have hn := Real.natLog_le_logb (X+1) 2
    have hl2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hd : Real.log (X+1:ℕ)/Real.log 2 ≤ 4*Real.log (X:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h := log_add_one_le_twice hX
      nlinarith
    norm_num only [Real.logb, Nat.cast_ofNat] at hn
    linarith

end

theorem conductorHarmonicBound_le {Q X : ℕ} (hQ : Q ≤ X)
    (hL : 1 ≤ Real.log X) :
    conductorHarmonicBound Q ≤ 3*Real.log (X:ℝ) := by
  unfold conductorHarmonicBound
  rw [Nat.cast_pow,Real.log_pow]
  have h := log_nat_monotone hQ
  grind

theorem rpow_absorption_of_exponents {x L a b a' b' c : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L^a ≤ x^b) (ha : a' ≤ a) (hb : b ≤ b') :
    x^(1-b')*L^c ≤ x*L^(c-a') :=
  by
      calc
        _ = _ := by
          rw [mul_assoc,←Real.rpow_add (lt_of_lt_of_le zero_lt_one hL),sub_add_cancel]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hL ha).trans (h.trans (Real.rpow_le_rpow_of_exponent_le hx hb))) (by positivity)
        _ = _ := by
          rw [mul_right_comm,←Real.rpow_add (lt_of_lt_of_le zero_lt_one hx),sub_add_cancel,Real.rpow_one]

theorem eventually_log_rpow_le_rpow (a : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^a ≤ x^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),one_mul] using h

theorem highConductorBlockBound_log_le {Q X T R k : ℕ} {A : ℝ}
    (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ Real.log X) (hQX : Q ≤ X)
    (hQ : (Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)* Real.log X ^(-A-10))
    (hR : Real.log X ^(A+10) ≤ R)
    (hk : k ≤ 6*Real.log X)
    (hT : T ≤ (X:ℝ)^(1/16:ℝ))
    (hTroot : X ^(1/32:ℝ) ≤ Real.sqrt (T+1:ℕ))
    (hpower : Real.log X ^(A+10) ≤ X ^(1/32:ℝ)) :
    highConductorBlockBound Q X T R k ≤
      8000*(X:ℝ)* Real.log (X:ℝ) ^(-A-3) := by
  let x : ℝ := X
  let L : ℝ := Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hQweak : (Q:ℝ) ≤ 4*x^(1/2:ℝ) := by
    apply hQ.trans
    exact (mul_le_mul_of_nonneg_left (by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL1
          (show -A-10 ≤ 0 by linarith)) (by positivity)).trans_eq (mul_one _)
  have hsnonneg := vaughanShortBound_nonneg Q X T
  have hHnonneg := (conductorHarmonicBound_pos Q).le
  have hshort := show vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)* Real.log (X:ℝ) ^2 by
      let x : ℝ := X
      let L : ℝ := Real.log x
      have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
      have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have htX : (T:ℝ) ≤ x := hT.trans (by
        simpa  using Real.rpow_le_rpow_of_exponent_le hx1
          (by norm_num : (1/16:ℝ) ≤ 1))
      have htL : Real.log (T:ℝ) ≤ L := log_nat_monotone (by change (T:ℝ) ≤ X at htX; exact_mod_cast htX)
      have hqL : Real.log Q ≤ L := log_nat_monotone hQX
      have hxxL : Real.log (X+1:ℕ) ≤ 2*L := log_add_one_le_twice hX
      have hqroot : Real.sqrt Q ≤ 2*x^(1/4:ℝ) := by
        apply (Real.sqrt_le_sqrt hQweak).trans_eq
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ←Real.rpow_mul hx.le]
        norm_num
      have hK : Real.sqrt Q*(1+Real.log Q) ≤ 4*x^(1/4:ℝ)*L := by
        calc
          _ ≤ 2*x^(1/4:ℝ) *(2*L) := mul_le_mul hqroot (by linarith)
            (by positivity) (by positivity)
          _ = _ := by ring
      have ht2 : (T*T:ℕ) ≤ x^(1/8:ℝ) := by
        calc
          _ = (T:ℝ)^2 := by push_cast; ring
          _ ≤ (x^(1/16))^2 := pow_le_pow_left₀ (Nat.cast_nonneg T) hT 2
          _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
      have httL : Real.log (T*T:ℕ) ≤ 2*L := by
        calc
          _ = 2*Real.log (T:ℝ) := by rw [Nat.cast_mul, ←pow_two,Real.log_pow]; norm_num
          _ ≤ _ := by linarith
      have he1 : x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have he2 : x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h1 : T*Real.log T ≤ x^(3/8:ℝ)*L^2 := by
        calc
          _ ≤ _ := mul_le_mul (hT.trans he1) htL (log_nat_nonneg _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have h2 : (T:ℝ)*(2*Real.log (X+1:ℕ)*(Real.sqrt Q*(1+Real.log Q))) ≤
          16*x^(3/8:ℝ)*L^2 := by
        calc
          _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
          _ = 16*x^(5/16:ℝ)*L^2 := by
            rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Real.rpow_add hx]; ring
          _ ≤ _ := by gcongr
      have h3 : ((T*T:ℕ):ℝ)*Real.log (T*T:ℕ) *(Real.sqrt Q*(1+Real.log Q)) ≤
          8*x^(3/8:ℝ)*L^2 := by
        calc
          _ ≤ x^(1/8:ℝ)*(2*L) *(4*x^(1/4:ℝ)*L) := by gcongr
          _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Real.rpow_add hx]; ring
      unfold vaughanShortBound
      dsimp only
      nlinarith
  have hshortAbs : x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3) := by
    convert rpow_absorption_of_exponents (c:=2) hx1 hL1 hpower
      (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hshortTotal : 2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3) := by
    calc
      _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2) := by gcongr
      _ = 256*(x^(7/8:ℝ)*L^2) := by
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, Real.rpow_add hx]; ring
      _ ≤ _ := by grind
  have hRpos : 0 < (R:ℝ) := (Real.rpow_pos_of_pos hL0 _).trans_le hR
  have habs2 : x^(31/32:ℝ)*L ≤ x*L^(-A-6) := by
    convert rpow_absorption_of_exponents (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32)) using 1 <;> norm_num
    grind
  have hb2 : 16*Real.sqrt (conductorHarmonicBound Q)*x/Real.sqrt (T+1:ℕ) ≤
      32*x*L^(-A-6) := by
    calc
      _ ≤ 16*(2*L)*x/x^(1/32:ℝ) := by
        apply div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hx _) hTroot
        gcongr
        apply (Real.sqrt_le_sqrt (conductorHarmonicBound_le hQX hL)).trans
        apply (Real.sqrt_le_left (by linarith)).mpr
        nlinarith
      _ = 32*(x^(31/32:ℝ)*L) := by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,Real.rpow_one]
        ring
      _ ≤ _ := by grind
  have hbracket := add_le_add (add_le_add (show 4*x/(R:ℝ) ≤ 4*x*L^(-A-6) by
      calc
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos hL0 _) hR
        _ = 4*x*L^(-A-10) := by
          rw [show -A-10=-(A+10) by ring,Real.rpow_neg hL0.le,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)) hb2) (show 4*Q*conductorHarmonicBound Q*Real.sqrt X ≤ 48*x*L^(-A-6) by
              calc
                _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ) := by
                  rw [Real.sqrt_eq_rpow]
                  gcongr
                  exact conductorHarmonicBound_le hQX hL
                _ = 48*x*L^(-A-9) := by
                  rw [show -A-9= -A-10 +1 by ring,Real.rpow_add hL0,Real.rpow_one]
                  have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←Real.rpow_add hx]; norm_num
                  grind
                _ ≤ _ := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity))
  have hlarge : k*(k+1)*Real.log (X+1:ℕ) *
      (4*x/(R:ℝ)+16*Real.sqrt (conductorHarmonicBound Q)*x/Real.sqrt (T+1:ℕ)+
        4*(Q:ℝ)*conductorHarmonicBound Q*Real.sqrt X) ≤ 7056*x*L^(-A-3) := by
    calc
      _ ≤ 84*L^3 *(84*x*L^(-A-6)) := by
        apply mul_le_mul (by
            calc
              _ ≤ 6*L *(7*L)*(2*L) := by
                gcongr
                · grind
                · exact log_add_one_le_twice hX
              _ = _ := by ring) (by grind) (by positivity) (by positivity)
      _ = _ := by
        rw [show -A-3= -A-6 +3 by ring,Real.rpow_add hL0]
        norm_num
        ring
  unfold highConductorBlockBound
  change _ ≤ 8000*x*L^(-A-3)
  nlinarith [mul_pos hx (Real.rpow_pos_of_pos hL0 (-A-3))]
