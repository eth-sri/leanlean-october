module

public import Erdos408.Analytic.VMVT
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Vinogradov–Korobov and Van der Corput Exponential Sum Bounds

Bounds for `∑_{n ∈ (lo, hi], n ≡ a [MOD k]} n^{i u}` on dyadic ranges `H ≤ lo + 1`, `hi ≤ 2 H`
without any zero-free half-plane hypothesis:
* Small `|u| ≤ (H / k)^{1/2}`: 2nd-order Euler–Maclaurin gives `≤ 12 H / (1 + |u|)`.
* Medium `(H / k)^{1/2} ≤ |u| ≤ (H / k)^{7/2}`: 2nd/3rd/4th-derivative Van der Corput gives
  `≤ C H (H / k)^{-1/24}`.
* Large `|u| ≥ (H / k)^{1/2}`: Vinogradov–Korobov via `VMVT.J_le_vmvt` gives
  `≤ 8 H exp(-c (log(H/k))³ / ((log |u|)² log(2 + log |u| / log(H/k))))`.
-/

@[expose] public section

namespace Erdos408.Analytic.VKExpSum

open Finset BigOperators Complex Real Erdos408.Analytic.VMVT

/-- `‖(n : ℂ) ^ (u * I)‖ ≤ 1` for every `n : ℕ` and `u : ℝ`. -/
lemma norm_natCast_cpow_I_mul_le (u : ℝ) (n : ℕ) : ‖(n : ℂ) ^ ((u : ℂ) * I)‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases hu : u = 0
    · simp [hu]
    · rw [Nat.cast_zero, zero_cpow (mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero), norm_zero]
      exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp

/-- `‖(x : ℂ) ^ (u * I)‖ = 1` for `0 < x`. -/
lemma norm_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ‖(x : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

/-- `(x : ℂ) ^ (u * I) = e(u * log x / (2 π))` for `0 < x`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * I)

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  simpa [e, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma e_mul_e (a b : ℝ) : e a * e b = e (a + b) := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

lemma ofReal_cpow_I_mul_eq_e {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (x : ℂ) ^ ((u : ℂ) * I) = e (u * Real.log x / (2 * Real.pi)) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    e]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp

/-- Complex conjugation reduces `u < 0` to `u > 0`. -/
lemma norm_sum_cpow_neg (S : Finset ℕ) (u : ℝ) :
    ‖∑ n ∈ S, (n : ℂ) ^ (((-u : ℝ) : ℂ) * I)‖ = ‖∑ n ∈ S, (n : ℂ) ^ ((u : ℂ) * I)‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1; refine sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases hu : u = 0
    · simp [hu]
    · rw [Nat.cast_zero, zero_cpow (mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero),
        zero_cpow (mul_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr hu)) I_ne_zero), map_zero]
  · rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring

/-! ### Section 1: 2nd-order Euler–Maclaurin for `1 ≤ |u| ≤ (H / k)^{1/2}` -/

section EulerMaclaurin

/-- 2nd-order Euler–Maclaurin on a unit interval `[0, 1]`:
`g 1 - ∫ t in 0..1, g t = (g 1 - g 0) / 2 - ∫ t in 0..1, ((t^2 - t) / 2) * g'' t`. -/
private lemma euler_maclaurin_unit {g g' g'' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hg'c : ContinuousOn g' (Set.uIcc (0 : ℝ) 1))
    (hg''c : ContinuousOn g'' (Set.uIcc (0 : ℝ) 1)) :
    g 1 - ∫ t in (0 : ℝ)..1, g t =
      (g 1 - g 0) / 2 - ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' t := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ)) (u' := fun _ : ℝ => (1 : ℂ))
    (v := g) (v' := g')
    (fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
      simpa using hd.ofReal_comp)
    hg (intervalIntegrable_const) (hg'c.intervalIntegrable)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => (((t ^ 2 - t) / 2 : ℝ) : ℂ)) (u' := fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ))
    (v := g') (v' := g'')
    (fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => (x ^ 2 - x) / 2) (t - 1 / 2) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hsub : HasDerivAt (fun x : ℝ => x ^ 2 - x) (2 * t - 1) t := hsq.sub (hasDerivAt_id t)
        convert hsub.div_const 2 using 1; ring
      exact hd.ofReal_comp)
    hg' ((by fun_prop : Continuous (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ))).intervalIntegrable 0 1)
    (hg''c.intervalIntegrable)
  simp only [one_mul] at h1
  have hbd1 : ((1 - 1 / 2 : ℝ) : ℂ) * g 1 - ((0 - 1 / 2 : ℝ) : ℂ) * g 0 = (g 1 + g 0) / 2 := by
    push_cast; ring
  have hbd2 : (((1 ^ 2 - 1) / 2 : ℝ) : ℂ) * g' 1 - (((0 ^ 2 - 0) / 2 : ℝ) : ℂ) * g' 0 = 0 := by
    norm_num
  rw [hbd1] at h1
  rw [hbd2] at h2
  linear_combination -h1 + h2

/-- Derivatives of `x ↦ ((k * x + r : ℝ) : ℂ) ^ s`. -/
private lemma hasDerivAt_lin_cpow {k r : ℝ} (s : ℂ) {x : ℝ} (hx : 0 < k * x + r) :
    HasDerivAt (fun y : ℝ => ((k * y + r : ℝ) : ℂ) ^ s)
      (s * (k : ℂ) * ((k * x + r : ℝ) : ℂ) ^ (s - 1)) x := by
  have hd : HasDerivAt (fun y : ℝ => k * y + r) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const r
  have hslit : ((k * x + r : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hx
  have hcp : HasDerivAt (fun z : ℂ => z ^ s) (s * ((k * x + r : ℝ) : ℂ) ^ (s - 1) * 1)
      ((k * x + r : ℝ) : ℂ) := (hasDerivAt_id _).cpow_const hslit
  have h2 : HasDerivAt (fun y : ℝ => ((k * y + r : ℝ) : ℂ) ^ s)
      (k • (s * ((k * x + r : ℝ) : ℂ) ^ (s - 1) * 1)) x := by
    simpa [Function.comp_def] using hcp.comp_ofReal.scomp x hd
  convert h2 using 1
  rw [Complex.real_smul]; ring

/-- 2nd-order Euler–Maclaurin bound for `1 ≤ |u| ≤ (H / k)^{1/2}` and `H / k ≥ 4`. -/
theorem norm_sum_Icc_cpow_small {H : ℝ} {k r A B : ℕ} {u : ℝ}
    (hk : 1 ≤ k) (hM : 4 ≤ H / k) (hAB : A ≤ B)
    (hlo : H ≤ (k : ℝ) * A + r) (hhi : (k : ℝ) * B + r ≤ 2 * H)
    (hu1 : 1 ≤ |u|) (hu2 : |u| ≤ (H / k) ^ (1 / 2 : ℝ)) :
    H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤ 10 / (1 + |u|) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hHpos : 0 < H := by have : 4 * (k : ℝ) ≤ H := (le_div_iff₀ hkpos).mp hM; linarith
  let g : ℝ → ℂ := fun x => (((k : ℝ) * x + r : ℝ) : ℂ) ^ ((u : ℂ) * I)
  let g' : ℝ → ℂ := fun x => ((u : ℂ) * I) * (k : ℂ) * (((k : ℝ) * x + r : ℝ) : ℂ) ^ ((u : ℂ) * I - 1)
  let g'' : ℝ → ℂ := fun x => ((u : ℂ) * I) * ((u : ℂ) * I - 1) * (k : ℂ) ^ 2 *
    (((k : ℝ) * x + r : ℝ) : ℂ) ^ ((u : ℂ) * I - 2)
  have hpos_on : ∀ x ∈ Set.Icc (A : ℝ) B, H ≤ (k : ℝ) * x + r ∧ (k : ℝ) * x + r ≤ 2 * H := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hdg : ∀ x ∈ Set.Icc (A : ℝ) B, HasDerivAt g (g' x) x := fun x hx => by
    simpa [g, g'] using hasDerivAt_lin_cpow ((u : ℂ) * I) (lt_of_lt_of_le hHpos (hpos_on x hx).1)
  have hdg' : ∀ x ∈ Set.Icc (A : ℝ) B, HasDerivAt g' (g'' x) x := fun x hx => by
    have h := (hasDerivAt_lin_cpow ((u : ℂ) * I - 1) (lt_of_lt_of_le hHpos (hpos_on x hx).1)).const_mul
      (((u : ℂ) * I) * (k : ℂ))
    convert h using 1; simp only [g'']; push_cast; ring
  have hcont_pow : ∀ (s : ℂ), ContinuousOn (fun x : ℝ => (((k : ℝ) * x + r : ℝ) : ℂ) ^ s) (Set.Icc (A : ℝ) B) :=
    fun s x hx => (hasDerivAt_lin_cpow s (lt_of_lt_of_le hHpos (hpos_on x hx).1)).continuousAt.continuousWithinAt
  -- Sum the unit-interval Euler–Maclaurin formula over `m ∈ Ico A B`.
  have hstep : ∀ m ∈ Finset.Ico A B,
      g ((m : ℝ) + 1) - ∫ x in (m : ℝ)..((m : ℝ) + 1), g x =
        (g ((m : ℝ) + 1) - g m) / 2 -
          ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t) := fun m hm => by
    have hmA : A ≤ m := (mem_Ico.mp hm).1
    have hmB : m + 1 ≤ B := (mem_Ico.mp hm).2
    have hsub : Set.MapsTo (fun t : ℝ => (m : ℝ) + t) (Set.uIcc (0 : ℝ) 1) (Set.Icc (A : ℝ) B) := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨by linarith [show (A : ℝ) ≤ m by exact_mod_cast hmA, ht.1],
        by linarith [show (m : ℝ) + 1 ≤ B by exact_mod_cast hmB, ht.2]⟩
    have hadd_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (m : ℝ) + x) 1 t := fun t => by
      simpa using (hasDerivAt_id t).const_add (m : ℝ)
    have hcomp := euler_maclaurin_unit (g := fun t => g ((m : ℝ) + t))
      (g' := fun t => g' ((m : ℝ) + t)) (g'' := fun t => g'' ((m : ℝ) + t))
      (fun t ht => by
        have h := (hdg ((m : ℝ) + t) (hsub ht)).scomp t (hadd_d t)
        rw [one_smul] at h; exact h)
      (fun t ht => by
        have h := (hdg' ((m : ℝ) + t) (hsub ht)).scomp t (hadd_d t)
        rw [one_smul] at h; exact h)
      (((hcont_pow _).const_mul _).comp (by fun_prop) hsub)
      (((hcont_pow _).const_mul _).comp (by fun_prop) hsub)
    have hint : ∫ t in (0 : ℝ)..1, g ((m : ℝ) + t) = ∫ x in (m : ℝ)..((m : ℝ) + 1), g x := by
      simp [add_comm]
    simpa [hint] using hcomp
  have hsum_step := sum_congr rfl hstep
  simp only [sum_sub_distrib] at hsum_step
  have hIcc_eq : ∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I) =
      g A + ∑ m ∈ Finset.Ico A B, g ((m : ℝ) + 1) := by
    have h1 : ∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I) =
        ∑ m ∈ Finset.Icc A B, g m := sum_congr rfl fun m _ => by simp only [g]; push_cast; rfl
    rw [h1]
    have hIcc_split : Finset.Icc A B = insert A (Finset.Ioc A B) := by
      ext m; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hIcc_split, sum_insert (by simp)]
    congr 1
    refine sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Ioc, mem_Ico] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_Ioc] at hm₁ hm₂; omega
    · intro m hm; refine ⟨m + 1, by simp only [mem_Ico, mem_Ioc] at hm ⊢; omega, by omega⟩
    · intro m hm; have : 1 ≤ m := by simp only [mem_Ioc] at hm; omega
      congr 1; rw [Nat.cast_sub this]; push_cast; ring
  have hint_sum : ∑ m ∈ Finset.Ico A B, ∫ x in (m : ℝ)..((m : ℝ) + 1), g x =
      ∫ x in (A : ℝ)..(B : ℝ), g x := by
    have hcont_g : ContinuousOn g (Set.Icc (A : ℝ) B) := hcont_pow _
    suffices ∀ n : ℕ, A ≤ n → n ≤ B →
        ∑ m ∈ Finset.Ico A n, ∫ x in (m : ℝ)..((m : ℝ) + 1), g x = ∫ x in (A : ℝ)..(n : ℝ), g x from
      this B hAB le_rfl
    intro n hAn
    induction n, hAn using Nat.le_induction with
    | base => intro _; simp
    | succ n hAn ih =>
      intro hnB
      rw [Finset.sum_Ico_succ_top hAn, ih (Nat.le_of_succ_le hnB)]
      have h1 : IntervalIntegrable g MeasureTheory.volume (A : ℝ) (n : ℝ) :=
        (hcont_g.mono (Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_of_succ_le hnB))).intervalIntegrable_of_Icc
          (by exact_mod_cast hAn)
      have h2 : IntervalIntegrable g MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        (hcont_g.mono (Set.Icc_subset_Icc (by exact_mod_cast hAn) (by exact_mod_cast hnB))).intervalIntegrable_of_Icc
          (by push_cast; linarith)
      simpa [Nat.cast_add, Nat.cast_one] using intervalIntegral.integral_add_adjacent_intervals h1 h2
  have htel : ∑ m ∈ Finset.Ico A B, (g ((m : ℝ) + 1) - g m) / 2 = (g B - g A) / 2 := by
    rw [← sum_div]
    congr 1
    suffices ∀ n : ℕ, A ≤ n → ∑ m ∈ Finset.Ico A n, (g ((m : ℝ) + 1) - g m) = g n - g A from this B hAB
    intro n hAn
    induction n, hAn using Nat.le_induction with
    | base => simp
    | succ n hAn ih => rw [Finset.sum_Ico_succ_top hAn, ih]; push_cast; ring
  -- Fundamental theorem of calculus for `∫_A^B g x dx`.
  have hint_val : ∫ x in (A : ℝ)..(B : ℝ), g x =
      ((((k : ℝ) * B + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) -
        (((k : ℝ) * A + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I)) / ((k : ℂ) * (1 + (u : ℂ) * I)) := by
    have hden : (k : ℂ) * (1 + (u : ℂ) * I) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) fun h => ?_
      have := congrArg Complex.re h; simp at this
    rw [sub_div]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
        (((k : ℝ) * x + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) / ((k : ℂ) * (1 + (u : ℂ) * I))) ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast hAB)] at hx
      have hd := (hasDerivAt_lin_cpow ((1 : ℂ) + (u : ℂ) * I)
        (lt_of_lt_of_le hHpos (hpos_on x hx).1)).div_const ((k : ℂ) * (1 + (u : ℂ) * I))
      convert hd using 1
      simp only [g, add_sub_cancel_left]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h10 : (1 : ℂ) + (u : ℂ) * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      push_cast; field_simp
    · exact (hcont_pow _).intervalIntegrable_of_Icc (by exact_mod_cast hAB)
  -- Norm bounds on the three pieces!
  have h1u : (1 + |u|) / 2 ≤ ‖(1 : ℂ) + (u : ℂ) * I‖ := by
    have hsq : ‖(1 : ℂ) + (u : ℂ) * I‖ ^ 2 = 1 + u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hle : ((1 + |u|) / 2) ^ 2 ≤ 1 + u ^ 2 := by
      have : (1 - |u|) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs u]
    nlinarith [norm_nonneg ((1 : ℂ) + (u : ℂ) * I)]
  have hnorm_int : ‖∫ x in (A : ℝ)..(B : ℝ), g x‖ ≤ 8 * H / (k * (1 + |u|)) := by
    rw [hint_val, norm_div, norm_mul, Complex.norm_natCast]
    have hnum : ‖(((k : ℝ) * B + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) -
        (((k : ℝ) * A + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I)‖ ≤ 4 * H := by
      have hB : ‖(((k : ℝ) * B + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I)‖ ≤ 2 * H := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hHpos (hpos_on B ⟨by exact_mod_cast hAB, le_rfl⟩).1)]
        simpa using hhi
      have hA : ‖(((k : ℝ) * A + r : ℝ) : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I)‖ ≤ 2 * H := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hHpos (hpos_on A ⟨le_rfl, by exact_mod_cast hAB⟩).1)]
        simpa using (hpos_on A ⟨le_rfl, by exact_mod_cast hAB⟩).2
      exact (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ (4 * H) / ((k : ℝ) * ((1 + |u|) / 2)) :=
          div_le_div₀ (by positivity) hnum (mul_pos hkpos (by positivity))
            (mul_le_mul_of_nonneg_left h1u hkpos.le)
      _ = 8 * H / (k * (1 + |u|)) := by field_simp; ring
  have hnorm_bd : ‖g A + (g B - g A) / 2‖ ≤ 1 := by
    have heq : g A + (g B - g A) / 2 = (g A + g B) / 2 := by ring
    rw [heq, norm_div, Complex.norm_ofNat]
    have hA : ‖g A‖ = 1 := norm_ofReal_cpow_I_mul (lt_of_lt_of_le hHpos (hpos_on A ⟨le_rfl, by exact_mod_cast hAB⟩).1) u
    have hB : ‖g B‖ = 1 := norm_ofReal_cpow_I_mul (lt_of_lt_of_le hHpos (hpos_on B ⟨by exact_mod_cast hAB, le_rfl⟩).1) u
    have := norm_add_le (g A) (g B)
    linarith
  have hnorm_rem : ‖∑ m ∈ Finset.Ico A B, ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ ≤
      u ^ 2 * k / (4 * H) := by
    have hterm : ∀ m ∈ Finset.Ico A B,
        ‖∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ ≤
          u ^ 2 * (k : ℝ) ^ 2 / (4 * H ^ 2) := fun m hm => by
      have hmA : A ≤ m := (mem_Ico.mp hm).1
      have hmB : m + 1 ≤ B := (mem_Ico.mp hm).2
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ ≤ u ^ 2 * (k : ℝ) ^ 2 / (4 * H ^ 2) := fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hxH : H ≤ (k : ℝ) * ((m : ℝ) + t) + r :=
          (hpos_on _ ⟨by linarith [show (A : ℝ) ≤ m by exact_mod_cast hmA, ht.1],
            by linarith [show (m : ℝ) + 1 ≤ B by exact_mod_cast hmB, ht.2]⟩).1
        have hber : |((t ^ 2 - t) / 2 : ℝ)| ≤ 1 / 8 := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 1 / 2)]
        have hg2 : ‖g'' ((m : ℝ) + t)‖ ≤ 2 * u ^ 2 * (k : ℝ) ^ 2 / H ^ 2 := by
          simp only [g'', norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
          have h1 : ‖(u : ℂ) * I - 1‖ ≤ |u| + 1 := by
            have := norm_sub_le ((u : ℂ) * I) 1; simpa using this
          have h2 : ‖(((k : ℝ) * ((m : ℝ) + t) + r : ℝ) : ℂ) ^ ((u : ℂ) * I - 2)‖ ≤ H ^ (-2 : ℝ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hHpos hxH)]
            simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
              re_ofNat, zero_sub]
            exact Real.rpow_le_rpow_of_nonpos hHpos hxH (by norm_num)
          have h3 : H ^ (-2 : ℝ) = (H ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hHpos.le, Real.rpow_natCast]
          rw [h3] at h2
          calc |u| * ‖(u : ℂ) * I - 1‖ * (k : ℝ) ^ 2 * ‖(((k : ℝ) * ((m : ℝ) + t) + r : ℝ) : ℂ) ^ ((u : ℂ) * I - 2)‖
              ≤ |u| * (|u| + 1) * (k : ℝ) ^ 2 * (H ^ 2)⁻¹ := by gcongr
            _ ≤ |u| * (2 * |u|) * (k : ℝ) ^ 2 * (H ^ 2)⁻¹ := by gcongr; linarith
            _ = 2 * u ^ 2 * (k : ℝ) ^ 2 / H ^ 2 := by rw [div_eq_mul_inv, ← sq_abs u]; ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |(t ^ 2 - t) / 2| * ‖g'' ((m : ℝ) + t)‖
            ≤ (1 / 8) * (2 * u ^ 2 * (k : ℝ) ^ 2 / H ^ 2) := mul_le_mul hber hg2 (norm_nonneg _) (by norm_num)
          _ = u ^ 2 * (k : ℝ) ^ 2 / (4 * H ^ 2) := by ring
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hBA : ((B - A : ℕ) : ℝ) * k ≤ H := by
      have h1 : (k : ℝ) * ((B : ℝ) - (A : ℝ)) ≤ H := by linarith
      rw [Nat.cast_sub hAB]; linarith
    calc ‖∑ m ∈ Finset.Ico A B, ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖
        ≤ ∑ m ∈ Finset.Ico A B, ‖∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico A B, (u ^ 2 * (k : ℝ) ^ 2 / (4 * H ^ 2)) := sum_le_sum hterm
      _ = ((B - A : ℕ) : ℝ) * (u ^ 2 * (k : ℝ) ^ 2 / (4 * H ^ 2)) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (((B - A : ℕ) : ℝ) * k) * (u ^ 2 * k / (4 * H ^ 2)) := by ring
      _ ≤ H * (u ^ 2 * k / (4 * H ^ 2)) := mul_le_mul_of_nonneg_right hBA (by positivity)
      _ = u ^ 2 * k / (4 * H) := by field_simp
  -- Combine all three pieces!
  have hsum_eq : ∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I) =
      (∫ x in (A : ℝ)..(B : ℝ), g x) + (g A + (g B - g A) / 2) -
        ∑ m ∈ Finset.Ico A B, ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t) := by
    rw [hIcc_eq]; rw [hint_sum, htel] at hsum_step; linear_combination hsum_step
  have hnorm_tot : ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤
      8 * H / (k * (1 + |u|)) + 1 + u ^ 2 * k / (4 * H) := by
    rw [hsum_eq]
    calc _ ≤ ‖(∫ x in (A : ℝ)..(B : ℝ), g x) + (g A + (g B - g A) / 2)‖ +
              ‖∑ m ∈ Finset.Ico A B, ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ :=
            norm_sub_le _ _
      _ ≤ ‖∫ x in (A : ℝ)..(B : ℝ), g x‖ + ‖g A + (g B - g A) / 2‖ +
            ‖∑ m ∈ Finset.Ico A B, ∫ t in (0 : ℝ)..1, (((t ^ 2 - t) / 2 : ℝ) : ℂ) * g'' ((m : ℝ) + t)‖ := by
            linarith [norm_add_le (∫ x in (A : ℝ)..(B : ℝ), g x) (g A + (g B - g A) / 2)]
      _ ≤ _ := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu_sq : u ^ 2 ≤ H / k := by
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ ((H / k) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu2 2
      _ = H / k := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have h1u_le_M : 1 + |u| ≤ H / k := by
    have hsqrt : (H / k) ^ (1 / 2 : ℝ) ≤ H / k / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have := Real.sq_sqrt (by positivity : 0 ≤ H / k)
      nlinarith [Real.sqrt_nonneg (H / k)]
    linarith
  have hpiece1 : H⁻¹ * (8 * H / (k * (1 + |u|))) ≤ 8 / (1 + |u|) := by
    have : H⁻¹ * (8 * H / (k * (1 + |u|))) = (8 / (1 + |u|)) / k := by field_simp
    rw [this]; exact div_le_self (by positivity) hk1
  have hpiece2 : H⁻¹ * 1 ≤ 1 / (1 + |u|) := by
    rw [mul_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (h1u_le_M.trans (div_le_self hHpos.le hk1))
  have hpiece3 : H⁻¹ * (u ^ 2 * k / (4 * H)) ≤ 1 / (1 + |u|) := by
    have h1 : H⁻¹ * (u ^ 2 * k / (4 * H)) ≤ 1 / (4 * H) := by
      have : u ^ 2 * k ≤ H := (le_div_iff₀ hkpos).mp hu_sq
      calc H⁻¹ * (u ^ 2 * k / (4 * H)) = (u ^ 2 * k) / (4 * H ^ 2) := by ring
        _ ≤ H / (4 * H ^ 2) := div_le_div_of_nonneg_right this (by positivity)
        _ = 1 / (4 * H) := by field_simp
    have h2 : 1 / (4 * H) ≤ 1 / (1 + |u|) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [div_le_self hHpos.le hk1])
    exact h1.trans h2
  calc H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖
      ≤ H⁻¹ * (8 * H / (k * (1 + |u|)) + 1 + u ^ 2 * k / (4 * H)) :=
        mul_le_mul_of_nonneg_left hnorm_tot (inv_nonneg.mpr hHpos.le)
    _ = H⁻¹ * (8 * H / (k * (1 + |u|))) + H⁻¹ * 1 + H⁻¹ * (u ^ 2 * k / (4 * H)) := by ring
    _ ≤ 8 / (1 + |u|) + 1 / (1 + |u|) + 1 / (1 + |u|) := by linarith
    _ = 10 / (1 + |u|) := by ring

end EulerMaclaurin

/-! ### Section 3: Discrete-grid Vinogradov–Korobov exponential sum bound -/

section VinogradovKorobov


private lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have heq : e x - e y = e y * (Complex.exp (((2 * Real.pi * (x - y) : ℝ) : ℂ) * I) - 1) := by
    simp only [e, mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [heq, norm_mul, norm_e, one_mul]
  set θ : ℝ := 2 * Real.pi * (x - y)
  have hftc : ∫ t in (0 : ℝ)..θ, I * Complex.exp ((t : ℂ) * I) = Complex.exp ((θ : ℂ) * I) - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp ((t : ℂ) * I)) (f' := fun t : ℝ => I * Complex.exp ((t : ℂ) * I))
      (a := 0) (b := θ)
      (fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
        convert h1.cexp using 1; ring)
      ((by fun_prop : Continuous fun t : ℝ => I * Complex.exp ((t : ℂ) * I)).intervalIntegrable 0 θ)
    simpa using h
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((t : ℂ) * I)‖ ≤ 1 := fun t _ => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [one_mul, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
  exact hle

private lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  simp only [e, Complex.ofReal_add, Complex.ofReal_intCast]
  rw [show (2 : ℂ) * (Real.pi : ℂ) * ((x : ℂ) + (n : ℂ)) * I =
    (2 : ℂ) * (Real.pi : ℂ) * (x : ℂ) * I + (n : ℂ) * (2 * Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Alternating Taylor remainder for `log (1 + t)` on `0 ≤ t ≤ 1/2`. -/
private lemma log_one_add_taylor_err {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (d : ℕ) :
    |Real.log (1 + t) - ∑ l ∈ Finset.range d, (-1 : ℝ) ^ l * t ^ (l + 1) / (l + 1)| ≤
      t ^ (d + 1) := by
  have hgeom : ∀ s : ℝ, 0 ≤ s →
      (1 + s)⁻¹ = (∑ l ∈ Finset.range d, (-s) ^ l) + (-s) ^ d / (1 + s) := fun s hs => by
    have h1s : (1 : ℝ) + s ≠ 0 := by linarith
    have hgs := geom_sum_mul (-s) d
    have hden : (-s) - 1 = -(1 + s) := by ring
    rw [hden] at hgs
    field_simp
    linear_combination hgs
  have hint_log : ∫ s in (0 : ℝ)..t, (1 + s)⁻¹ = Real.log (1 + t) := by
    have hcont_inv : ContinuousOn (fun s : ℝ => (1 + s)⁻¹) (Set.Icc 0 t) :=
      (continuousOn_const.div (by fun_prop : ContinuousOn (fun s : ℝ => 1 + s) _)
        fun s hs => by linarith [hs.1]).congr fun s _ => (one_div _).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Real.log (1 + s)) (f' := fun s : ℝ => (1 + s)⁻¹) (a := 0) (b := t)
      (fun s hs => by
        rw [Set.uIcc_of_le ht0] at hs
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
        simpa [one_div] using h1.log (by linarith [hs.1] : (1 : ℝ) + s ≠ 0))
      (hcont_inv.intervalIntegrable_of_Icc ht0)
    simp only [add_zero, Real.log_one, sub_zero] at hftc
    exact hftc
  have hint_term : ∀ l : ℕ, ∫ s in (0 : ℝ)..t, (-s) ^ l = (-1 : ℝ) ^ l * t ^ (l + 1) / (l + 1) := fun l => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (-1 : ℝ) ^ l * s ^ (l + 1) / (l + 1)) (f' := fun s : ℝ => (-s) ^ l)
      (a := 0) (b := t)
      (fun s _ => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * s ^ l) s := by
          simpa using hasDerivAt_pow (l + 1) s
        have h2 := (h1.const_mul ((-1 : ℝ) ^ l)).div_const ((l : ℝ) + 1)
        convert h2 using 1
        have hne : (l : ℝ) + 1 ≠ 0 := by positivity
        rw [neg_eq_neg_one_mul, mul_pow]
        push_cast; field_simp)
      ((by fun_prop : Continuous fun s : ℝ => (-s) ^ l).intervalIntegrable 0 t)
    simp only [zero_pow (Nat.succ_ne_zero l), mul_zero, zero_div, sub_zero] at hftc
    exact hftc
  have hint_rem : IntervalIntegrable (fun s : ℝ => (-s) ^ d / (1 + s)) MeasureTheory.volume 0 t :=
    ((by fun_prop : Continuous fun s : ℝ => (-s) ^ d).continuousOn.div (by fun_prop)
      fun s hs => by linarith [hs.1]).intervalIntegrable_of_Icc ht0
  have hint_sum : ∫ s in (0 : ℝ)..t, (∑ l ∈ Finset.range d, (-s) ^ l) =
      ∑ l ∈ Finset.range d, (-1 : ℝ) ^ l * t ^ (l + 1) / (l + 1) := by
    rw [intervalIntegral.integral_finset_sum fun l _ =>
      (by fun_prop : Continuous fun s : ℝ => (-s) ^ l).intervalIntegrable 0 t]
    exact sum_congr rfl fun l _ => hint_term l
  have hdiff : Real.log (1 + t) - ∑ l ∈ Finset.range d, (-1 : ℝ) ^ l * t ^ (l + 1) / (l + 1) =
      ∫ s in (0 : ℝ)..t, (-s) ^ d / (1 + s) := by
    rw [← hint_log, ← hint_sum]
    have hcongr : ∫ s in (0 : ℝ)..t, (1 + s)⁻¹ =
        ∫ s in (0 : ℝ)..t, ((∑ l ∈ Finset.range d, (-s) ^ l) + (-s) ^ d / (1 + s)) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le ht0] at hs; exact hgeom s hs.1
    rw [hcongr, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ => ∑ l ∈ Finset.range d, (-s) ^ l).intervalIntegrable 0 t)
      hint_rem]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖(-s) ^ d / (1 + s)‖ ≤ t ^ d := fun s hs => by
    rw [Set.uIoc_of_le ht0] at hs
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hs.1, abs_of_pos (by linarith [hs.1])]
    calc s ^ d / (1 + s) ≤ s ^ d / 1 := div_le_div_of_nonneg_left (pow_nonneg hs.1.le d) zero_lt_one (by linarith [hs.1])
      _ = s ^ d := div_one _
      _ ≤ t ^ d := pow_le_pow_left₀ hs.1.le hs.2 d
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_nonneg ht0] at hle
  calc _ ≤ t ^ d * t := hle
    _ = t ^ (d + 1) := (pow_succ t d).symm

/-- Shift averaging: `‖∑_{m ∈ Icc A B} f m‖ ≤ P⁻¹ ∑_{m ∈ Icc A B} ‖∑_{x ∈ Icc 1 P} f (m + x)‖ + 2 P`. -/
private lemma shift_avg_norm_le {A B P : ℕ} (hAB : A ≤ B) (hP : 1 ≤ P)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ m ∈ Finset.Icc A B, f m‖ ≤
      (P : ℝ)⁻¹ * ∑ m ∈ Finset.Icc A B, ‖∑ x ∈ Finset.Icc (1 : ℕ) P, f (m + x)‖ + 2 * P := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hshift_err : ∀ x ∈ Finset.Icc (1 : ℕ) P,
      ‖∑ m ∈ Finset.Icc A B, f m - ∑ m ∈ Finset.Icc A B, f (m + x)‖ ≤ 2 * (P : ℝ) := fun x hx => by
    have hxP : x ≤ P := (mem_Icc.mp hx).2
    have himg : ∑ m ∈ Finset.Icc A B, f (m + x) = ∑ n ∈ Finset.Icc (A + x) (B + x), f n := by
      have hset : Finset.Icc (A + x) (B + x) = (Finset.Icc A B).image (· + x) := by
        ext n; simp only [mem_Icc, mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨n - x, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨m, ⟨h1, h2⟩, h3⟩ => by omega⟩
      rw [hset, sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    rw [himg]
    set S₁ := Finset.Icc A B
    set S₂ := Finset.Icc (A + x) (B + x)
    have hsplit : ∑ n ∈ S₁, f n - ∑ n ∈ S₂, f n =
        (∑ n ∈ S₁ \ S₂, f n) - ∑ n ∈ S₂ \ S₁, f n := by
      have h1 : ∑ n ∈ S₁, f n = ∑ n ∈ S₁ \ S₂, f n + ∑ n ∈ S₁ ∩ S₂, f n := by
        rw [← sum_union (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2),
          sdiff_union_inter]
      have h2 : ∑ n ∈ S₂, f n = ∑ n ∈ S₂ \ S₁, f n + ∑ n ∈ S₂ ∩ S₁, f n := by
        rw [← sum_union (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2),
          sdiff_union_inter]
      rw [inter_comm] at h2; linear_combination h1 - h2
    rw [hsplit]
    have hc1 : (S₁ \ S₂).card ≤ x := by
      have hsub : S₁ \ S₂ ⊆ Finset.Ico A (A + x) := fun n hn => by
        simp only [S₁, S₂, mem_sdiff, mem_Icc, mem_Ico] at hn ⊢; omega
      exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hc2 : (S₂ \ S₁).card ≤ x := by
      have hsub : S₂ \ S₁ ⊆ Finset.Ioc B (B + x) := fun n hn => by
        simp only [S₁, S₂, mem_sdiff, mem_Icc, mem_Ioc] at hn ⊢; omega
      exact (card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hb1 : ‖∑ n ∈ S₁ \ S₂, f n‖ ≤ (x : ℝ) :=
      (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hf n).trans (by
        rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc1))
    have hb2 : ‖∑ n ∈ S₂ \ S₁, f n‖ ≤ (x : ℝ) :=
      (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hf n).trans (by
        rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc2))
    have hxPr : (x : ℝ) ≤ P := by exact_mod_cast hxP
    exact (norm_sub_le _ _).trans (by linarith)
  have havg : (P : ℂ) * ∑ m ∈ Finset.Icc A B, f m =
      (∑ m ∈ Finset.Icc A B, ∑ x ∈ Finset.Icc (1 : ℕ) P, f (m + x)) +
      ∑ x ∈ Finset.Icc (1 : ℕ) P, (∑ m ∈ Finset.Icc A B, f m - ∑ m ∈ Finset.Icc A B, f (m + x)) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sum_comm]
    ring
  have hnorm : (P : ℝ) * ‖∑ m ∈ Finset.Icc A B, f m‖ ≤
      (∑ m ∈ Finset.Icc A B, ‖∑ x ∈ Finset.Icc (1 : ℕ) P, f (m + x)‖) + (P : ℝ) * (2 * P) := by
    have h1 := congrArg norm havg
    rw [norm_mul, Complex.norm_natCast] at h1
    rw [h1]
    have h2 : ‖∑ x ∈ Finset.Icc (1 : ℕ) P, (∑ m ∈ Finset.Icc A B, f m - ∑ m ∈ Finset.Icc A B, f (m + x))‖ ≤
        (P : ℝ) * (2 * P) :=
      (norm_sum_le _ _).trans ((sum_le_sum hshift_err).trans (by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) h2)
  have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hPpos.le)
  have hL : (P : ℝ)⁻¹ * ((P : ℝ) * ‖∑ m ∈ Finset.Icc A B, f m‖) = ‖∑ m ∈ Finset.Icc A B, f m‖ := by
    field_simp
  have hR : (P : ℝ)⁻¹ * ((∑ m ∈ Finset.Icc A B, ‖∑ x ∈ Finset.Icc (1 : ℕ) P, f (m + x)‖) +
      (P : ℝ) * (2 * P)) =
      (P : ℝ)⁻¹ * ∑ m ∈ Finset.Icc A B, ‖∑ x ∈ Finset.Icc (1 : ℕ) P, f (m + x)‖ + 2 * P := by
    field_simp
  linarith

open Classical in
/-- Overlap count for a sequence `f` on `Icc A B` with lower spacing `Δ` and range diameter `Δ' (B - A)`. -/
private lemma mod_one_overlap_card_le {A B : ℕ} (hAB : A ≤ B) (f : ℕ → ℝ) {Δ Δ' δ : ℝ}
    (hΔ : 0 < Δ) (hΔ' : 0 ≤ Δ') (hδ : 0 < δ) (y : ℝ)
    (hlow : ∀ m₁ ∈ Finset.Icc A B, ∀ m₂ ∈ Finset.Icc A B, m₁ < m₂ → Δ * ((m₂ : ℝ) - m₁) ≤ |f m₂ - f m₁|)
    (hrange : ∀ m ∈ Finset.Icc A B, |f m - f A| ≤ Δ' * ((B : ℝ) - A)) :
    (((Finset.Icc A B).filter (fun m => ∃ n : ℤ, |f m - (y + n)| ≤ δ)).card : ℝ) ≤
      (2 * Δ' * ((B : ℝ) - A) + 2 * δ + 1) * (2 * δ / Δ + 1) := by
  classical
  set R : ℝ := Δ' * ((B : ℝ) - A) + δ
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hΔ' (by linarith [show (A : ℝ) ≤ B by exact_mod_cast hAB])) hδ.le
  set loN : ℤ := ⌈f A - y - R⌉
  set hiN : ℤ := ⌊f A - y + R⌋
  set Nset := Finset.Icc loN hiN
  have hcov : (Finset.Icc A B).filter (fun m => ∃ n : ℤ, |f m - (y + n)| ≤ δ) ⊆
      Nset.biUnion fun n => (Finset.Icc A B).filter (fun m => |f m - (y + n)| ≤ δ) := by
    intro m hm
    obtain ⟨hmI, n, hn⟩ := mem_filter.mp hm
    refine mem_biUnion.mpr ⟨n, mem_Icc.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨hmI, hn⟩⟩
    · refine Int.ceil_le.mpr ?_
      have h1 := hrange m hmI
      rw [abs_le] at h1 hn
      linarith
    · refine Int.le_floor.mpr ?_
      have h1 := hrange m hmI
      rw [abs_le] at h1 hn
      linarith
  have hfiber : ∀ n : ℤ,
      (((Finset.Icc A B).filter (fun m => |f m - (y + n)| ≤ δ)).card : ℝ) ≤ 2 * δ / Δ + 1 := fun n => by
    set Fn := (Finset.Icc A B).filter (fun m => |f m - (y + n)| ≤ δ)
    rcases Fn.eq_empty_or_nonempty with hE | hne
    · rw [hE, card_empty, Nat.cast_zero]; positivity
    · let m₁ := Fn.min' hne
      let m₂ := Fn.max' hne
      have hm1 : m₁ ∈ Fn := min'_mem Fn hne
      have hm2 : m₂ ∈ Fn := max'_mem Fn hne
      have hsub : Fn ⊆ Finset.Icc m₁ m₂ := fun m hm => mem_Icc.mpr ⟨min'_le Fn m hm, le_max' Fn m hm⟩
      have h12 : m₁ ≤ m₂ := min'_le Fn m₂ hm2
      have hdiff : ((m₂ : ℝ) - m₁) ≤ 2 * δ / Δ := by
        rcases eq_or_lt_of_le h12 with heq | hlt
        · rw [heq, sub_self]; positivity
        · have hsp := hlow m₁ (mem_filter.mp hm1).1 m₂ (mem_filter.mp hm2).1 hlt
          have htri : |f m₂ - f m₁| ≤ 2 * δ := by
            have ha := (mem_filter.mp hm1).2
            have hb := (mem_filter.mp hm2).2
            rw [abs_le] at ha hb ⊢; constructor <;> linarith
          exact (le_div_iff₀' hΔ).mpr (hsp.trans htri)
      have hcard : Fn.card ≤ m₂ - m₁ + 1 :=
        (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hcast : ((m₂ - m₁ + 1 : ℕ) : ℝ) = (m₂ : ℝ) - m₁ + 1 := by
        rw [Nat.cast_add, Nat.cast_sub h12, Nat.cast_one]
      exact (show (Fn.card : ℝ) ≤ ((m₂ - m₁ + 1 : ℕ) : ℝ) by exact_mod_cast hcard).trans
        (by linarith)
  have hNcard : (Nset.card : ℝ) ≤ 2 * R + 1 := by
    by_cases hle : loN ≤ hiN
    · rw [Int.card_Icc]
      have h1 : (hiN + 1 - loN).toNat = (hiN - loN + 1).toNat := by congr 1; omega
      rw [h1]
      have h2 : (((hiN - loN + 1).toNat : ℕ) : ℝ) = (hiN : ℝ) - loN + 1 := by
        have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ hiN - loN + 1)
        exact_mod_cast this
      rw [h2]
      have hlo_le : f A - y - R ≤ (loN : ℝ) := Int.le_ceil _
      have hhi_le : (hiN : ℝ) ≤ f A - y + R := Int.floor_le _
      linarith
    · rw [show Nset = ∅ from Finset.Icc_eq_empty hle, card_empty, Nat.cast_zero]; linarith
  have htot := card_le_card hcov |>.trans card_biUnion_le
  have htotR : (((Finset.Icc A B).filter (fun m => ∃ n : ℤ, |f m - (y + n)| ≤ δ)).card : ℝ) ≤
      ∑ n ∈ Nset, (((Finset.Icc A B).filter (fun m => |f m - (y + n)| ≤ δ)).card : ℝ) := by
    exact_mod_cast htot
  calc _ ≤ ∑ _n ∈ Nset, (2 * δ / Δ + 1) := htotR.trans (sum_le_sum fun n _ => hfiber n)
    _ = (Nset.card : ℝ) * (2 * δ / Δ + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) * (2 * δ / Δ + 1) := mul_le_mul_of_nonneg_right hNcard (by positivity)
    _ = (2 * Δ' * ((B : ℝ) - A) + 2 * δ + 1) * (2 * δ / Δ + 1) := by simp only [R]; ring

open Classical in
/-- Each coordinate interval of radius `δ` around `α (mod 1)` contains at least `M_grid * δ` grid points in `Fin M_grid`. -/
private lemma grid_box_card_ge {M_grid : ℕ} (hMg : 4 ≤ M_grid) {δ : ℝ}
    (hδ1 : 2 / (M_grid : ℝ) ≤ δ) (hδ2 : δ ≤ 1 / 4) (α : ℝ) :
    (M_grid : ℝ) * δ ≤
      (((Finset.univ : Finset (Fin M_grid)).filter
        (fun c : Fin M_grid => ∃ n : ℤ, |(c.1 : ℝ) / M_grid - α - n| ≤ δ)).card : ℝ) := by
  classical
  have hMgpos : (0 : ℝ) < M_grid := by exact_mod_cast (by omega : 0 < M_grid)
  have hMδ : 2 ≤ (M_grid : ℝ) * δ := (div_le_iff₀' hMgpos).mp hδ1
  set a : ℤ := ⌈(M_grid : ℝ) * (α - δ)⌉
  set b : ℤ := ⌊(M_grid : ℝ) * (α + δ)⌋
  have hab : a ≤ b := by
    have h1 : (a : ℝ) < (M_grid : ℝ) * (α - δ) + 1 := Int.ceil_lt_add_one _
    have h2 : (M_grid : ℝ) * (α + δ) - 1 < (b : ℝ) := Int.sub_one_lt_floor _
    have hlt : (a : ℝ) < (b : ℝ) + 1 := by nlinarith
    have : a < b + 1 := by exact_mod_cast hlt
    omega
  have hspan : b - a < (M_grid : ℤ) := by
    have h1 : (M_grid : ℝ) * (α - δ) ≤ (a : ℝ) := Int.le_ceil _
    have h2 : (b : ℝ) ≤ (M_grid : ℝ) * (α + δ) := Int.floor_le _
    have hlt : ((b - a : ℤ) : ℝ) < (M_grid : ℝ) := by
      push_cast; nlinarith [show (4 : ℝ) ≤ M_grid by exact_mod_cast hMg]
    exact_mod_cast hlt
  have hMg_posZ : (0 : ℤ) < M_grid := by omega
  let phi : ℤ → Fin M_grid := fun z =>
    ⟨(z % (M_grid : ℤ)).toNat, by
      have hmod1 : 0 ≤ z % (M_grid : ℤ) := Int.emod_nonneg z (by omega)
      have hmod2 : z % (M_grid : ℤ) < (M_grid : ℤ) := Int.emod_lt_of_pos z hMg_posZ
      omega⟩
  have hinj : Set.InjOn phi (Finset.Icc a b) := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : (z₁ % (M_grid : ℤ)).toNat = (z₂ % (M_grid : ℤ)).toNat := congrArg Fin.val heq
    have hm1 := Int.emod_nonneg z₁ (by omega : (M_grid : ℤ) ≠ 0)
    have hm2 := Int.emod_nonneg z₂ (by omega : (M_grid : ℤ) ≠ 0)
    have hmod : z₁ % (M_grid : ℤ) = z₂ % (M_grid : ℤ) := by omega
    have hdiv1 := Int.mul_ediv_add_emod z₁ (M_grid : ℤ)
    have hdiv2 := Int.mul_ediv_add_emod z₂ (M_grid : ℤ)
    have hq : (M_grid : ℤ) * (z₁ / (M_grid : ℤ) - z₂ / (M_grid : ℤ)) = z₁ - z₂ := by linarith
    have hz1 := mem_Icc.mp hz₁
    have hz2 := mem_Icc.mp hz₂
    have hq0 : z₁ / (M_grid : ℤ) - z₂ / (M_grid : ℤ) = 0 := by nlinarith
    nlinarith
  have hsub : (Finset.Icc a b).image phi ⊆
      (Finset.univ : Finset (Fin M_grid)).filter (fun c : Fin M_grid => ∃ n : ℤ, |(c.1 : ℝ) / M_grid - α - n| ≤ δ) := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    refine mem_filter.mpr ⟨mem_univ _, -(z / (M_grid : ℤ)), ?_⟩
    have hm := Int.emod_nonneg z (by omega : (M_grid : ℤ) ≠ 0)
    have hval : ((phi z).1 : ℝ) = ((z % (M_grid : ℤ) : ℤ) : ℝ) := by
      simp only [phi]; exact_mod_cast Int.toNat_of_nonneg hm
    rw [hval]
    have hdiv : ((z % (M_grid : ℤ) : ℤ) : ℝ) + (M_grid : ℝ) * ((z / (M_grid : ℤ) : ℤ) : ℝ) = (z : ℝ) := by
      have := Int.mul_ediv_add_emod z (M_grid : ℤ)
      exact_mod_cast (by linarith : z % (M_grid : ℤ) + (M_grid : ℤ) * (z / (M_grid : ℤ)) = z)
    have hsub_eq : ((z % (M_grid : ℤ) : ℤ) : ℝ) / (M_grid : ℝ) - α - ((-(z / (M_grid : ℤ)) : ℤ) : ℝ) =
        (z : ℝ) / (M_grid : ℝ) - α := by
      push_cast; field_simp; linarith
    rw [hsub_eq, abs_le]
    have hz1 : (M_grid : ℝ) * (α - δ) ≤ (z : ℝ) :=
      (Int.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hz).1)
    have hz2 : (z : ℝ) ≤ (M_grid : ℝ) * (α + δ) :=
      (by exact_mod_cast (mem_Icc.mp hz).2 : (z : ℝ) ≤ b).trans (Int.floor_le _)
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hMgpos]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hMgpos]; nlinarith
  have hcard_Icc : (M_grid : ℝ) * δ ≤ ((Finset.Icc a b).card : ℝ) := by
    rw [Int.card_Icc]
    have h1 : (b + 1 - a).toNat = (b - a + 1).toNat := by congr 1; omega
    rw [h1]
    have h2 : (((b - a + 1).toNat : ℕ) : ℝ) = (b : ℝ) - a + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ b - a + 1)
    rw [h2]
    have ha_lt : (a : ℝ) < (M_grid : ℝ) * (α - δ) + 1 := Int.ceil_lt_add_one _
    have hb_gt : (M_grid : ℝ) * (α + δ) - 1 < (b : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hcard_le : (Finset.Icc a b).card ≤
      ((Finset.univ : Finset (Fin M_grid)).filter (fun c => ∃ n : ℤ, |(c.1 : ℝ) / M_grid - α - n| ≤ δ)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  exact hcard_Icc.trans (by exact_mod_cast hcard_le)

open Classical in
/-- Discrete-grid double-counting bound connecting `VMVT.J_le_vmvt` to the set `G` of large Weyl sums. -/
private lemma vk_double_count_bound {deg r_v P A B : ℕ} (hdeg : 2 ≤ deg) (hP : 1 ≤ P) (hAB : A ≤ B)
    {η K : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hK0 : 0 ≤ K)
    (α : ℕ → Fin deg → ℝ) (l₀ : Fin deg)
    (hoverlap : ∀ y : ℝ,
      (((Finset.Icc A B).filter (fun m => ∃ n : ℤ,
        |α m l₀ - (y + n)| ≤ η / (8 * Real.pi * deg * (P : ℝ) ^ (l₀.1 + 1)))).card : ℝ) ≤ K) :
    let s := deg ^ 2 + deg * r_v
    let G := (Finset.Icc A B).filter (fun m => η * (P : ℝ) ≤
      ‖∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))‖)
    (G.card : ℝ) ≤
      K * vmvtConst deg r_v * (P : ℝ) ^ (delta deg r_v) *
        (8 * Real.pi * deg / η) ^ deg * (2 / η) ^ (2 * s) := by
  classical
  intro s G
  have hdegpos : (0 : ℝ) < deg := by exact_mod_cast (by omega : 0 < deg)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let δ : Fin deg → ℝ := fun l => η / (8 * Real.pi * deg * (P : ℝ) ^ (l.1 + 1))
  have hδ_pos : ∀ l : Fin deg, 0 < δ l := fun l => by positivity
  have hδ_le : ∀ l : Fin deg, δ l ≤ 1 / 4 := fun l => by
    have hden : 4 * η ≤ 8 * Real.pi * deg * (P : ℝ) ^ (l.1 + 1) := by
      have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (l.1 + 1) := one_le_pow₀ (by exact_mod_cast hP)
      have h2 : (2 : ℝ) ≤ deg := by exact_mod_cast hdeg
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h12 : (2 : ℝ) ≤ (deg : ℝ) * (P : ℝ) ^ (l.1 + 1) := by nlinarith
      nlinarith
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  -- Pick a sufficiently large grid size `M_grid`.
  set M_grid : ℕ := max (2 * s * P ^ deg + 5) (⌈2 / (η / (8 * Real.pi * deg * (P : ℝ) ^ deg))⌉₊ + 4)
  have hMg_ge4 : 4 ≤ M_grid := le_trans (by omega) (le_max_left _ _)
  have hMg_gt : 2 * s * P ^ deg < M_grid := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have hMg_pos : (0 : ℝ) < M_grid := by exact_mod_cast (by omega : 0 < M_grid)
  have hMg_δ : ∀ l : Fin deg, 2 / (M_grid : ℝ) ≤ δ l := fun l => by
    have hPl : (P : ℝ) ^ (l.1 + 1) ≤ (P : ℝ) ^ deg :=
      pow_le_pow_right₀ (by exact_mod_cast hP) (Nat.succ_le_of_lt l.2)
    have hδ_min : η / (8 * Real.pi * deg * (P : ℝ) ^ deg) ≤ δ l :=
      div_le_div_of_nonneg_left hη0.le (by positivity) (mul_le_mul_of_nonneg_left hPl (by positivity))
    have h1 : 2 / (η / (8 * Real.pi * deg * (P : ℝ) ^ deg)) ≤ (M_grid : ℝ) := by
      have hle_nat : ⌈2 / (η / (8 * Real.pi * deg * (P : ℝ) ^ deg))⌉₊ + 4 ≤ M_grid := le_max_right _ _
      calc _ ≤ (⌈2 / (η / (8 * Real.pi * deg * (P : ℝ) ^ deg))⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈2 / (η / (8 * Real.pi * deg * (P : ℝ) ^ deg))⌉₊ + 4 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (M_grid : ℝ) := by exact_mod_cast hle_nat
    exact ((div_le_iff₀ hMg_pos).mpr (by
      have := (div_le_iff₀ (by positivity : 0 < η / (8 * Real.pi * deg * (P : ℝ) ^ deg))).mp h1
      linarith)).trans hδ_min
  -- Define `Box m ⊆ (Fin deg → Fin M_grid)` as the product of coordinate boxes.
  let coordBox : ℕ → (l : Fin deg) → Finset (Fin M_grid) := fun m l =>
    (Finset.univ : Finset (Fin M_grid)).filter (fun c => ∃ n : ℤ, |(c.1 : ℝ) / M_grid - α m l - n| ≤ δ l)
  let Box : ℕ → Finset (Fin deg → Fin M_grid) := fun m => Fintype.piFinset (coordBox m)
  -- For `m ∈ G` and `c ∈ Box m`, the grid Weyl sum has norm `≥ η * P / 2`.
  let Wg : (Fin deg → Fin M_grid) → ℂ := fun c =>
    ∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), eM M_grid (∑ l : Fin deg, ((c l).1 : ℤ) * x ^ (l.1 + 1))
  have heM_eq : ∀ c : Fin deg → Fin M_grid, ∀ x : ℤ,
      eM M_grid (∑ l : Fin deg, ((c l).1 : ℤ) * x ^ (l.1 + 1)) =
        e (∑ l : Fin deg, ((c l).1 : ℝ) / M_grid * (x : ℝ) ^ (l.1 + 1)) := fun c x => by
    simp only [eM, e]
    congr 1
    rw [show ((∑ l : Fin deg, ((c l).1 : ℤ) * x ^ (l.1 + 1) : ℤ) : ℂ) =
      ∑ l : Fin deg, (((c l).1 : ℝ) : ℂ) * ((x : ℝ) : ℂ) ^ (l.1 + 1) by push_cast; rfl]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun l _ => ?_
    have hM0 : (M_grid : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hWg_ge : ∀ m ∈ G, ∀ c ∈ Box m, (η * (P : ℝ) / 2) ≤ ‖Wg c‖ := fun m hm c hc => by
    have hmG : η * (P : ℝ) ≤
        ‖∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))‖ :=
      (mem_filter.mp hm).2
    have hcoord : ∀ l : Fin deg, ∃ n : ℤ, |((c l).1 : ℝ) / M_grid - α m l - n| ≤ δ l := fun l =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hc l)).2
    choose nvec hnvec using hcoord
    have hpt : ∀ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
        ‖e (∑ l : Fin deg, ((c l).1 : ℝ) / M_grid * (x : ℝ) ^ (l.1 + 1)) -
          e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))‖ ≤ η / 4 := fun x hx => by
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (mem_Icc.mp hx).1
      have hxP : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast (mem_Icc.mp hx).2
      have hshift_e : e (∑ l : Fin deg, ((c l).1 : ℝ) / M_grid * (x : ℝ) ^ (l.1 + 1)) =
          e (∑ l : Fin deg, (((c l).1 : ℝ) / M_grid - nvec l) * (x : ℝ) ^ (l.1 + 1)) := by
        have hsum : (∑ l : Fin deg, ((c l).1 : ℝ) / M_grid * (x : ℝ) ^ (l.1 + 1)) =
            (∑ l : Fin deg, (((c l).1 : ℝ) / M_grid - nvec l) * (x : ℝ) ^ (l.1 + 1)) +
              ((∑ l : Fin deg, nvec l * x ^ (l.1 + 1) : ℤ) : ℝ) := by
          push_cast; rw [← sum_add_distrib]
          refine sum_congr rfl fun l _ => by ring
        rw [hsum, e_add_int]
      rw [hshift_e]
      refine (norm_e_sub_le _ _).trans ?_
      rw [← sum_sub_distrib]
      have habs : |∑ l : Fin deg, ((((c l).1 : ℝ) / M_grid - nvec l) * (x : ℝ) ^ (l.1 + 1) -
            α m l * (x : ℝ) ^ (l.1 + 1))| ≤ η / (8 * Real.pi) := by
        calc _ ≤ ∑ l : Fin deg, |(((c l).1 : ℝ) / M_grid - α m l - nvec l) * (x : ℝ) ^ (l.1 + 1)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ => by congr 1; ring))
          _ ≤ ∑ l : Fin deg, δ l * (P : ℝ) ^ (l.1 + 1) := sum_le_sum fun l _ => by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ x by linarith) (l.1 + 1))]
              exact mul_le_mul (hnvec l) (pow_le_pow_left₀ (by linarith) hxP _) (by positivity) (hδ_pos l).le
          _ = ∑ _l : Fin deg, (η / (8 * Real.pi * deg)) := sum_congr rfl fun l _ => by
              simp only [δ]; field_simp
          _ = η / (8 * Real.pi) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      calc 2 * Real.pi * _ ≤ 2 * Real.pi * (η / (8 * Real.pi)) :=
            mul_le_mul_of_nonneg_left habs h2pi_pos.le
        _ = η / 4 := by field_simp; ring
    have hdiff : ‖Wg c - ∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))‖ ≤
        η / 4 * (P : ℝ) := by
      have heq : Wg c - ∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1)) =
          ∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
            (e (∑ l : Fin deg, ((c l).1 : ℝ) / M_grid * (x : ℝ) ^ (l.1 + 1)) -
              e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))) := by
        simp only [Wg, heM_eq, sum_sub_distrib]
      rw [heq]
      calc _ ≤ ∑ _x ∈ Finset.Icc (1 : ℤ) (P : ℤ), (η / 4) := (norm_sum_le _ _).trans (sum_le_sum hpt)
        _ = ((Finset.Icc (1 : ℤ) (P : ℤ)).card : ℝ) * (η / 4) := by rw [sum_const, nsmul_eq_mul]
        _ = (P : ℝ) * (η / 4) := by
            rw [Int.card_Icc, show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Int.toNat_natCast]
        _ = η / 4 * (P : ℝ) := by ring
    have htri := norm_sub_norm_le
      (∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))) (Wg c)
    rw [norm_sub_rev] at htri
    linarith [mul_pos hη0 hPpos]
  -- Lower bound on `Box m` cardinality.
  have hBox_card : ∀ m : ℕ, (M_grid : ℝ) ^ deg * (∏ l : Fin deg, δ l) ≤ ((Box m).card : ℝ) := fun m => by
    have hprod : ((Box m).card : ℝ) = ∏ l : Fin deg, ((coordBox m l).card : ℝ) := by
      simp only [Box, Fintype.card_piFinset, Nat.cast_prod]
    rw [hprod, show (M_grid : ℝ) ^ deg * (∏ l : Fin deg, δ l) = ∏ l : Fin deg, ((M_grid : ℝ) * δ l) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]]
    exact Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ =>
      grid_box_card_ge hMg_ge4 (hMg_δ l) (hδ_le l) (α m l)
  -- Upper bound on overlap of `Box m` at any fixed `c : Fin deg → Fin M_grid`.
  have hfiber_le : ∀ c : Fin deg → Fin M_grid,
      ((G.filter (fun m => c ∈ Box m)).card : ℝ) ≤ K := fun c => by
    have hsub : G.filter (fun m => c ∈ Box m) ⊆
        (Finset.Icc A B).filter (fun m => ∃ n : ℤ,
          |α m l₀ - (((c l₀).1 : ℝ) / M_grid + n)| ≤ η / (8 * Real.pi * deg * (P : ℝ) ^ (l₀.1 + 1))) := by
      intro m hm
      obtain ⟨hmG, hcm⟩ := mem_filter.mp hm
      obtain ⟨n, hn⟩ := (mem_filter.mp (Fintype.mem_piFinset.mp hcm l₀)).2
      refine mem_filter.mpr ⟨(mem_filter.mp hmG).1, -n, ?_⟩
      have heq : α m l₀ - (((c l₀).1 : ℝ) / M_grid + ((-n : ℤ) : ℝ)) =
          -(((c l₀).1 : ℝ) / M_grid - α m l₀ - (n : ℝ)) := by push_cast; ring
      rw [heq, abs_neg]; exact hn
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hoverlap (((c l₀).1 : ℝ) / M_grid))
  -- Double counting: `G.card * M_grid^deg * (∏ δ) * (η P / 2)^(2s) ≤ K * M_grid^deg * J s deg P`.
  have hprod_δ_pos : 0 < ∏ l : Fin deg, δ l := Finset.prod_pos fun l _ => hδ_pos l
  have hLHS : (G.card : ℝ) * ((M_grid : ℝ) ^ deg * (∏ l : Fin deg, δ l)) * (η * (P : ℝ) / 2) ^ (2 * s) ≤
      ∑ m ∈ G, ∑ c ∈ Box m, ‖Wg c‖ ^ (2 * s) := by
    calc (G.card : ℝ) * ((M_grid : ℝ) ^ deg * (∏ l : Fin deg, δ l)) * (η * (P : ℝ) / 2) ^ (2 * s)
        = ∑ _m ∈ G, (((M_grid : ℝ) ^ deg * (∏ l : Fin deg, δ l)) * (η * (P : ℝ) / 2) ^ (2 * s)) := by
            rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ m ∈ G, ((Box m).card : ℝ) * (η * (P : ℝ) / 2) ^ (2 * s) := sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (hBox_card m) (by positivity)
      _ = ∑ m ∈ G, ∑ _c ∈ Box m, (η * (P : ℝ) / 2) ^ (2 * s) := sum_congr rfl fun m _ => by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ G, ∑ c ∈ Box m, ‖Wg c‖ ^ (2 * s) := sum_le_sum fun m hm =>
            sum_le_sum fun c hc => pow_le_pow_left₀ (by positivity) (hWg_ge m hm c hc) (2 * s)
  have hRHS : ∑ m ∈ G, ∑ c ∈ Box m, ‖Wg c‖ ^ (2 * s) ≤
      K * ((M_grid : ℝ) ^ deg * (J s deg P : ℝ)) := by
    have hswap : ∑ m ∈ G, ∑ c ∈ Box m, ‖Wg c‖ ^ (2 * s) =
        ∑ c : Fin deg → Fin M_grid, ((G.filter (fun m => c ∈ Box m)).card : ℝ) * ‖Wg c‖ ^ (2 * s) := by
      have h1 : ∀ m ∈ G, ∑ c ∈ Box m, ‖Wg c‖ ^ (2 * s) =
          ∑ c : Fin deg → Fin M_grid, if c ∈ Box m then ‖Wg c‖ ^ (2 * s) else 0 := fun m _ => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap]
    have hfour := fourier_J_eq s deg P M_grid hMg_gt
    calc _ ≤ ∑ c : Fin deg → Fin M_grid, K * ‖Wg c‖ ^ (2 * s) := sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_right (hfiber_le c) (by positivity)
      _ = K * ∑ c : Fin deg → Fin M_grid, ‖Wg c‖ ^ (2 * s) := (mul_sum _ _ _).symm
      _ = K * ((M_grid : ℝ) ^ deg * (J s deg P : ℝ)) := by rw [← hfour]
  -- Cancel `M_grid^deg` and plug in `J_le_vmvt`!
  have hJ := J_le_vmvt deg hdeg r_v P hP
  have hprod_δ_eq : ∏ l : Fin deg, δ l =
      (η / (8 * Real.pi * deg)) ^ deg * ((P : ℝ) ^ (deg * (deg + 1) / 2))⁻¹ := by
    have h1 : ∏ l : Fin deg, δ l =
        (∏ _l : Fin deg, (η / (8 * Real.pi * deg))) * (∏ l : Fin deg, ((P : ℝ) ^ (l.1 + 1))⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun l _ => by simp only [δ]; rw [div_eq_mul_inv, mul_inv, ← mul_assoc]; rfl
    rw [h1, Finset.prod_const, card_univ, Fintype.card_fin, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum_fin : ∑ l : Fin deg, (l.1 + 1) = deg * (deg + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) deg]
      have h3 : ∑ k ∈ Finset.range deg, (k + 1) = ∑ k ∈ Finset.range (deg + 1), k := by
        rw [Finset.sum_range_succ' (fun i => i), Nat.add_zero]
      rw [h3, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
    rw [hsum_fin]
  have hcomb : (G.card : ℝ) * (∏ l : Fin deg, δ l) * (η * (P : ℝ) / 2) ^ (2 * s) ≤
      K * (J s deg P : ℝ) := by
    have hMg_pow : 0 < (M_grid : ℝ) ^ deg := pow_pos hMg_pos deg
    have h1 : (M_grid : ℝ) ^ deg * ((G.card : ℝ) * (∏ l : Fin deg, δ l) * (η * (P : ℝ) / 2) ^ (2 * s)) ≤
        (M_grid : ℝ) ^ deg * (K * (J s deg P : ℝ)) := by linarith [hLHS.trans hRHS]
    exact le_of_mul_le_mul_left h1 hMg_pow
  have hJ_split : (P : ℝ) ^ (2 * (s : ℝ) - ((deg * (deg + 1) : ℕ) : ℝ) / 2 + delta deg r_v) =
      (P : ℝ) ^ (2 * s) * ((P : ℝ) ^ (deg * (deg + 1) / 2))⁻¹ * (P : ℝ) ^ (delta deg r_v) := by
    have heven : ((deg * (deg + 1) : ℕ) : ℝ) / 2 = ((deg * (deg + 1) / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self deg)) (by norm_num)]
      norm_num
    rw [heven, Real.rpow_add hPpos, Real.rpow_sub hPpos, ← Real.rpow_natCast (P : ℝ) (2 * s),
      ← Real.rpow_natCast (P : ℝ) (deg * (deg + 1) / 2), div_eq_mul_inv]
    push_cast; rfl
  have hJ' : (J s deg P : ℝ) ≤
      vmvtConst deg r_v * ((P : ℝ) ^ (2 * s) * ((P : ℝ) ^ (deg * (deg + 1) / 2))⁻¹ * (P : ℝ) ^ (delta deg r_v)) := by
    rw [← hJ_split]; exact hJ
  have hden_pos : 0 < (∏ l : Fin deg, δ l) * (η * (P : ℝ) / 2) ^ (2 * s) :=
    mul_pos hprod_δ_pos (by positivity)
  rw [mul_assoc] at hcomb
  calc (G.card : ℝ) ≤ (K * (J s deg P : ℝ)) / ((∏ l : Fin deg, δ l) * (η * (P : ℝ) / 2) ^ (2 * s)) :=
        (le_div_iff₀ hden_pos).mpr hcomb
    _ ≤ (K * (vmvtConst deg r_v * ((P : ℝ) ^ (2 * s) * ((P : ℝ) ^ (deg * (deg + 1) / 2))⁻¹ *
          (P : ℝ) ^ (delta deg r_v)))) /
        (((η / (8 * Real.pi * deg)) ^ deg * ((P : ℝ) ^ (deg * (deg + 1) / 2))⁻¹) *
          (η * (P : ℝ) / 2) ^ (2 * s)) := by
        rw [← hprod_δ_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hK0) hden_pos.le
    _ = K * vmvtConst deg r_v * (P : ℝ) ^ (delta deg r_v) *
        (8 * Real.pi * deg / η) ^ deg * (2 / η) ^ (2 * s) := by
        have hP_ne : (P : ℝ) ≠ 0 := hPpos.ne'
        have hη_ne : η ≠ 0 := hη0.ne'
        have hpi_ne : (8 * Real.pi * deg : ℝ) ≠ 0 := by positivity
        rw [show (η * (P : ℝ) / 2) ^ (2 * s) = (η / 2) ^ (2 * s) * (P : ℝ) ^ (2 * s) by
          rw [← mul_pow]; congr 1; ring]
        rw [div_pow, div_pow, div_pow, div_pow]
        field_simp

/-- Lower/upper spacing for `m ↦ (-1)^(j-1) * v / (2π j) * (k / (k * m + r))^j` on `Icc A B`. -/
private lemma alpha_j_spacing {H v : ℝ} {k r A B j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hHpos : 0 < H) (hvpos : 0 < v) (hlo : H ≤ (k : ℝ) * A + r) (hhi : (k : ℝ) * B + r ≤ 2 * H) :
    let M : ℝ := H / k
    let f : ℕ → ℝ := fun m => (-1 : ℝ) ^ (j - 1) * v / (2 * Real.pi * j) * ((k : ℝ) / ((k : ℝ) * m + r)) ^ j
    (∀ m₁ ∈ Finset.Icc A B, ∀ m₂ ∈ Finset.Icc A B, m₁ < m₂ →
      (v / (2 * Real.pi * (2 : ℝ) ^ (j + 1) * M ^ (j + 1))) * ((m₂ : ℝ) - m₁) ≤ |f m₂ - f m₁|) ∧
    (∀ m ∈ Finset.Icc A B,
      |f m - f A| ≤ (v / (2 * Real.pi * M ^ (j + 1))) * ((B : ℝ) - A)) := by
  intro M f
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hMpos : 0 < M := div_pos hHpos hkpos
  have hpow_diff : ∀ m₁ m₂ : ℕ, m₁ ∈ Finset.Icc A B → m₂ ∈ Finset.Icc A B → m₁ ≤ m₂ →
      let a₁ := (k : ℝ) * m₁ + r
      let a₂ := (k : ℝ) * m₂ + r
      ((j : ℝ) * (k : ℝ) * ((m₂ : ℝ) - m₁)) / ((2 : ℝ) ^ (j + 1) * H ^ (j + 1)) ≤
        a₁⁻¹ ^ j - a₂⁻¹ ^ j ∧
      a₁⁻¹ ^ j - a₂⁻¹ ^ j ≤ ((j : ℝ) * (k : ℝ) * ((m₂ : ℝ) - m₁)) / H ^ (j + 1) := fun m₁ m₂ hm₁ hm₂ hle => by
    intro a₁ a₂
    have ha1_lo : H ≤ a₁ := by nlinarith [show (A : ℝ) ≤ m₁ by exact_mod_cast (mem_Icc.mp hm₁).1]
    have ha1_hi : a₁ ≤ 2 * H := by nlinarith [show (m₁ : ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hm₁).2]
    have ha2_lo : H ≤ a₂ := by nlinarith [show (A : ℝ) ≤ m₂ by exact_mod_cast (mem_Icc.mp hm₂).1]
    have ha2_hi : a₂ ≤ 2 * H := by nlinarith [show (m₂ : ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hm₂).2]
    have ha1_pos : 0 < a₁ := lt_of_lt_of_le hHpos ha1_lo
    have ha2_pos : 0 < a₂ := lt_of_lt_of_le hHpos ha2_lo
    have hgeom : a₁⁻¹ ^ j - a₂⁻¹ ^ j =
        (a₁⁻¹ - a₂⁻¹) * ∑ i ∈ Finset.range j, a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) := by
      have h := geom_sum₂_mul (a₁⁻¹) (a₂⁻¹) j
      linarith
    have hdiff_inv : a₁⁻¹ - a₂⁻¹ = (k : ℝ) * ((m₂ : ℝ) - m₁) / (a₁ * a₂) := by
      have : a₂ - a₁ = (k : ℝ) * ((m₂ : ℝ) - m₁) := by simp only [a₁, a₂]; ring
      field_simp; linarith
    have hm12_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := by linarith [show (m₁ : ℝ) ≤ m₂ by exact_mod_cast hle]
    have hsum_lo : (j : ℝ) / ((2 * H) ^ (j - 1)) ≤ ∑ i ∈ Finset.range j, a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) := by
      calc (j : ℝ) / (2 * H) ^ (j - 1) = ∑ _i ∈ Finset.range j, ((2 * H) ^ (j - 1))⁻¹ := by
            rw [sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ∑ i ∈ Finset.range j, a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) := sum_le_sum fun i hi => by
            have hilt : i < j := mem_range.mp hi
            have h1 : (2 * H)⁻¹ ^ i ≤ a₁⁻¹ ^ i := pow_le_pow_left₀ (by positivity) (inv_anti₀ ha1_pos ha1_hi) i
            have h2 : (2 * H)⁻¹ ^ (j - 1 - i) ≤ a₂⁻¹ ^ (j - 1 - i) :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ ha2_pos ha2_hi) _
            calc ((2 * H) ^ (j - 1))⁻¹ = (2 * H)⁻¹ ^ (j - 1) := (inv_pow _ _).symm
              _ = (2 * H)⁻¹ ^ i * (2 * H)⁻¹ ^ (j - 1 - i) := by rw [← pow_add, show i + (j - 1 - i) = j - 1 by omega]
              _ ≤ a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsum_hi : ∑ i ∈ Finset.range j, a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) ≤ (j : ℝ) / H ^ (j - 1) := by
      calc _ ≤ ∑ _i ∈ Finset.range j, (H ^ (j - 1))⁻¹ := sum_le_sum fun i hi => by
            have hilt : i < j := mem_range.mp hi
            have h1 : a₁⁻¹ ^ i ≤ H⁻¹ ^ i := pow_le_pow_left₀ (by positivity) (inv_anti₀ hHpos ha1_lo) i
            have h2 : a₂⁻¹ ^ (j - 1 - i) ≤ H⁻¹ ^ (j - 1 - i) :=
              pow_le_pow_left₀ (by positivity) (inv_anti₀ hHpos ha2_lo) _
            calc a₁⁻¹ ^ i * a₂⁻¹ ^ (j - 1 - i) ≤ H⁻¹ ^ i * H⁻¹ ^ (j - 1 - i) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = H⁻¹ ^ (j - 1) := by rw [← pow_add, show i + (j - 1 - i) = j - 1 by omega]
              _ = (H ^ (j - 1))⁻¹ := inv_pow H (j - 1)
        _ = (j : ℝ) / H ^ (j - 1) := by rw [sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv]
    rw [hgeom, hdiff_inv]
    constructor
    · have hinv_lo : (k : ℝ) * ((m₂ : ℝ) - m₁) / (4 * H ^ 2) ≤ (k : ℝ) * ((m₂ : ℝ) - m₁) / (a₁ * a₂) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha1_pos ha2_pos) (by nlinarith)
      have hpow_eq : (4 * H ^ 2) * (2 * H) ^ (j - 1) = (2 : ℝ) ^ (j + 1) * H ^ (j + 1) := by
        rw [mul_pow, show (4 : ℝ) * H ^ 2 * ((2 : ℝ) ^ (j - 1) * H ^ (j - 1)) =
          ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (j - 1)) * (H ^ 2 * H ^ (j - 1)) by ring,
          ← pow_add, ← pow_add, show 2 + (j - 1) = j + 1 by omega]
      calc ((j : ℝ) * (k : ℝ) * ((m₂ : ℝ) - m₁)) / ((2 : ℝ) ^ (j + 1) * H ^ (j + 1))
          = ((k : ℝ) * ((m₂ : ℝ) - m₁) / (4 * H ^ 2)) * ((j : ℝ) / (2 * H) ^ (j - 1)) := by
              rw [← hpow_eq]; ring
        _ ≤ _ := mul_le_mul hinv_lo hsum_lo (by positivity) (by positivity)
    · have hinv_hi : (k : ℝ) * ((m₂ : ℝ) - m₁) / (a₁ * a₂) ≤ (k : ℝ) * ((m₂ : ℝ) - m₁) / H ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hHpos 2) (by nlinarith)
      have hpow_eq : H ^ 2 * H ^ (j - 1) = H ^ (j + 1) := by rw [← pow_add, show 2 + (j - 1) = j + 1 by omega]
      calc _ ≤ ((k : ℝ) * ((m₂ : ℝ) - m₁) / H ^ 2) * ((j : ℝ) / H ^ (j - 1)) :=
            mul_le_mul hinv_hi hsum_hi (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((j : ℝ) * (k : ℝ) * ((m₂ : ℝ) - m₁)) / H ^ (j + 1) := by rw [← hpow_eq]; ring
  have habs_f : ∀ m₁ m₂ : ℕ, m₁ ∈ Finset.Icc A B → m₂ ∈ Finset.Icc A B → m₁ ≤ m₂ →
      |f m₂ - f m₁| = v / (2 * Real.pi * j) * (k : ℝ) ^ j *
        (((k : ℝ) * m₁ + r)⁻¹ ^ j - ((k : ℝ) * m₂ + r)⁻¹ ^ j) := fun m₁ m₂ hm₁ hm₂ hle => by
    have hnn : 0 ≤ ((k : ℝ) * m₁ + r)⁻¹ ^ j - ((k : ℝ) * m₂ + r)⁻¹ ^ j := by
      have hm12_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := by linarith [show (m₁ : ℝ) ≤ m₂ by exact_mod_cast hle]
      exact le_trans (div_nonneg (mul_nonneg (by positivity) hm12_nn) (by positivity))
        (hpow_diff m₁ m₂ hm₁ hm₂ hle).1
    have hfact : f m₂ - f m₁ =
        -((-1 : ℝ) ^ (j - 1)) * (v / (2 * Real.pi * j) * (k : ℝ) ^ j *
          (((k : ℝ) * m₁ + r)⁻¹ ^ j - ((k : ℝ) * m₂ + r)⁻¹ ^ j)) := by
      simp only [f, div_eq_mul_inv, mul_pow]; ring
    rw [hfact, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) hnn)]
  have hMk : (k : ℝ) ^ (j + 1) / H ^ (j + 1) = (M ^ (j + 1))⁻¹ := by
    simp only [M]; rw [div_pow, inv_div]
  constructor
  · intro m₁ hm₁ m₂ hm₂ hlt
    rw [habs_f m₁ m₂ hm₁ hm₂ hlt.le]
    have h1 := (hpow_diff m₁ m₂ hm₁ hm₂ hlt.le).1
    calc (v / (2 * Real.pi * (2 : ℝ) ^ (j + 1) * M ^ (j + 1))) * ((m₂ : ℝ) - m₁)
        = v / (2 * Real.pi * j) * (k : ℝ) ^ j * (((j : ℝ) * (k : ℝ) * ((m₂ : ℝ) - m₁)) /
            ((2 : ℝ) ^ (j + 1) * H ^ (j + 1))) := by
            have : (k : ℝ) ^ j * (k : ℝ) = (k : ℝ) ^ (j + 1) := (pow_succ _ _).symm
            simp only [M]; rw [div_pow]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro m hm
    have hAm : A ≤ m := (mem_Icc.mp hm).1
    have hmB : (m : ℝ) - A ≤ (B : ℝ) - A := by linarith [show (m : ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hm).2]
    have hA_mem : A ∈ Finset.Icc A B := mem_Icc.mpr ⟨le_rfl, hAm.trans (mem_Icc.mp hm).2⟩
    rw [habs_f A m hA_mem hm hAm]
    have h1 := (hpow_diff A m hA_mem hm hAm).2
    calc _ ≤ v / (2 * Real.pi * j) * (k : ℝ) ^ j * (((j : ℝ) * (k : ℝ) * ((m : ℝ) - A)) / H ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (v / (2 * Real.pi * M ^ (j + 1))) * ((m : ℝ) - A) := by
          simp only [M]; rw [div_pow]; field_simp; ring
      _ ≤ (v / (2 * Real.pi * M ^ (j + 1))) * ((B : ℝ) - A) :=
          mul_le_mul_of_nonneg_left hmB (by positivity)

private lemma vk_delta_le {deg : ℕ} (hdeg6 : 6 ≤ deg) :
    let r_v : ℕ := ⌈3 * (deg : ℝ) * Real.log deg⌉₊ + 2 * deg
    0 ≤ delta deg r_v ∧ delta deg r_v ≤ 1 / 12 := by
  intro r_v
  have hdeg_pos : (0 : ℝ) < deg := by exact_mod_cast (by omega : 0 < deg)
  have hinv_le : (deg : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ deg))
  have hbase_nn : 0 ≤ 1 - 1 / (deg : ℝ) := by rw [one_div]; linarith
  refine ⟨mul_nonneg (by positivity) (pow_nonneg hbase_nn _), ?_⟩
  simp only [delta, one_div]
  have h1 : (1 - (deg : ℝ)⁻¹) ^ r_v ≤ Real.exp (-(r_v : ℝ) / deg) := by
    have hbase : 1 - (deg : ℝ)⁻¹ ≤ Real.exp (-(deg : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (-(deg : ℝ)⁻¹)]
    calc (1 - (deg : ℝ)⁻¹) ^ r_v ≤ (Real.exp (-(deg : ℝ)⁻¹)) ^ r_v :=
          pow_le_pow_left₀ (by linarith) hbase r_v
      _ = Real.exp (-(r_v : ℝ) / deg) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hrv_ge : 3 * Real.log deg + 2 ≤ (r_v : ℝ) / deg := by
    have : 3 * (deg : ℝ) * Real.log deg + 2 * deg ≤ (r_v : ℝ) := by
      simp only [r_v]; push_cast; linarith [Nat.le_ceil (3 * (deg : ℝ) * Real.log deg)]
    exact (le_div_iff₀ hdeg_pos).mpr (by linarith)
  have hexp_le : Real.exp (-(r_v : ℝ) / deg) ≤ (deg : ℝ) ^ (-3 : ℝ) * Real.exp (-2) := by
    calc Real.exp (-(r_v : ℝ) / deg) ≤ Real.exp (-(3 * Real.log deg + 2)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = Real.exp (-3 * Real.log deg) * Real.exp (-2) := by rw [← Real.exp_add]; congr 1; ring
      _ = (deg : ℝ) ^ (-3 : ℝ) * Real.exp (-2) := by rw [Real.rpow_def_of_pos hdeg_pos]; congr 2; ring
  have hdeg_sq : (deg : ℝ) * (deg + 1) / 2 ≤ (deg : ℝ) ^ 2 := by
    nlinarith [show (6 : ℝ) ≤ deg by exact_mod_cast hdeg6]
  have he2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  have h3 : (deg : ℝ) ^ 2 * ((deg : ℝ) ^ (-3 : ℝ) * Real.exp (-2)) ≤ 1 / 12 := by
    rw [← Real.rpow_two, ← mul_assoc, ← Real.rpow_add hdeg_pos,
      show (2 : ℝ) + -3 = -1 by norm_num, Real.rpow_neg_one]
    have hinv : (deg : ℝ)⁻¹ ≤ 1 / 6 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hdeg6)
    nlinarith [Real.exp_pos (-2 : ℝ)]
  push_cast
  calc (deg : ℝ) * ((deg : ℝ) + 1) / 2 * (1 - (deg : ℝ)⁻¹) ^ r_v
      ≤ (deg : ℝ) ^ 2 * ((deg : ℝ) ^ (-3 : ℝ) * Real.exp (-2)) :=
        mul_le_mul hdeg_sq (h1.trans hexp_le) (by positivity) (by positivity)
    _ ≤ 1 / 12 := h3
    _ = 12⁻¹ := one_div 12

private lemma vk_const_le_rpow {M lam : ℝ} {j : ℕ} (hM : 16 ≤ M) (hlam_ge : 1 / 2 ≤ lam)
    (hj1 : 1 ≤ j) (hj_le : (j : ℝ) ≤ lam + 1 / 2)
    (hcond : (4e7 : ℝ) * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2 ≤ Real.log M) :
    let deg : ℕ := 3 * j + 3
    let r_v : ℕ := ⌈3 * (deg : ℝ) * Real.log deg⌉₊ + 2 * deg
    let s : ℕ := deg ^ 2 + deg * r_v
    (2 : ℝ) ^ (2 * j + 8) * vmvtConst deg r_v * (8 * Real.pi * deg) ^ deg * (2 : ℝ) ^ (2 * s) ≤
      M ^ (1 / 36 : ℝ) := by
  intro deg r_v s
  have hMpos : 0 < M := by linarith
  have hdeg6 : 6 ≤ deg := by omega
  have hdeg2 : 2 ≤ deg := by omega
  have hdeg_pos : (0 : ℝ) < deg := by exact_mod_cast (by omega : 0 < deg)
  have hlogdeg_gt : (1 : ℝ) < Real.log deg := by
    have h6 : Real.exp 1 < 6 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 6 := Real.log_lt_log (Real.exp_pos 1) h6
      _ ≤ Real.log deg := Real.log_le_log (by norm_num) (by exact_mod_cast hdeg6)
  have hlam2_ge : (5 / 2 : ℝ) ≤ lam + 2 := by linarith
  have hdeg_le_lam : (deg : ℝ) ≤ 3 * (lam + 2) := by simp only [deg]; push_cast; linarith
  have hlogdeg_le : Real.log deg ≤ 3 * Real.log (lam + 2) := by
    have h3e : (3 : ℝ) ≤ Real.exp (2 * Real.log (lam + 2)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_two]
      nlinarith only [hlam2_ge]
    have hlog3 : Real.log 3 ≤ 2 * Real.log (lam + 2) := by
      calc Real.log 3 ≤ Real.log (Real.exp (2 * Real.log (lam + 2))) := Real.log_le_log (by norm_num) h3e
        _ = 2 * Real.log (lam + 2) := Real.log_exp _
    calc Real.log deg ≤ Real.log (3 * (lam + 2)) := Real.log_le_log hdeg_pos hdeg_le_lam
      _ = Real.log 3 + Real.log (lam + 2) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 3 * Real.log (lam + 2) := by linarith
  have hrv1_le : (r_v : ℝ) + 1 ≤ 7 * (deg : ℝ) * Real.log deg := by
    have hceil : (⌈3 * (deg : ℝ) * Real.log deg⌉₊ : ℝ) < 3 * (deg : ℝ) * Real.log deg + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2d : 2 * (deg : ℝ) + 2 ≤ 4 * (deg : ℝ) * Real.log deg := by nlinarith [show (6 : ℝ) ≤ deg by exact_mod_cast hdeg6]
    simp only [r_v]; push_cast; linarith
  have hs_le : (s : ℝ) ≤ 8 * (deg : ℝ) ^ 2 * Real.log deg := by
    simp only [s]; push_cast; nlinarith [show (6 : ℝ) ≤ deg by exact_mod_cast hdeg6]
  have hvmvt := vmvtConst_le_exp hdeg2 (r := r_v)
  have hlog2 : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have hlog_vmvt : 20 * ((r_v : ℝ) + 1) * ((deg : ℝ) ^ 2 * ((r_v : ℝ) + 1) + (deg : ℝ) ^ 3 * Real.log deg) ≤
      1120 * (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 := by
    have hinner : (deg : ℝ) ^ 2 * ((r_v : ℝ) + 1) + (deg : ℝ) ^ 3 * Real.log deg ≤
        8 * (deg : ℝ) ^ 3 * Real.log deg := by nlinarith [pow_pos hdeg_pos 2]
    nlinarith [mul_le_mul hrv1_le hinner (by positivity) (by positivity)]
  have hlog_2j : (2 * j + 8 : ℝ) * Real.log 2 ≤ 10 * (deg : ℝ) := by
    have : (2 * j + 8 : ℝ) ≤ 10 * (deg : ℝ) := by simp only [deg]; push_cast; linarith
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hlog_8pi : (deg : ℝ) * Real.log (8 * Real.pi * deg) ≤ 5 * (deg : ℝ) ^ 2 * Real.log deg := by
    have h1 : 8 * Real.pi * (deg : ℝ) ≤ (deg : ℝ) ^ 5 := by
      have h6 : (6 : ℝ) ≤ deg := by exact_mod_cast hdeg6
      have h4 : 8 * Real.pi ≤ 32 := by linarith [Real.pi_lt_four]
      have h32 : (32 : ℝ) ≤ (deg : ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) h6 4]
      calc 8 * Real.pi * (deg : ℝ) ≤ (deg : ℝ) ^ 4 * (deg : ℝ) := mul_le_mul_of_nonneg_right (h4.trans h32) hdeg_pos.le
        _ = (deg : ℝ) ^ 5 := by ring
    have h2 : Real.log (8 * Real.pi * deg) ≤ 5 * Real.log deg := by
      calc Real.log (8 * Real.pi * deg) ≤ Real.log ((deg : ℝ) ^ 5) := Real.log_le_log (by positivity) h1
        _ = 5 * Real.log deg := by rw [Real.log_pow]; norm_num
    calc (deg : ℝ) * Real.log (8 * Real.pi * deg) ≤ (deg : ℝ) * (5 * Real.log deg) :=
          mul_le_mul_of_nonneg_left h2 hdeg_pos.le
      _ ≤ 5 * (deg : ℝ) ^ 2 * Real.log deg := by
          have hsq : (deg : ℝ) ≤ (deg : ℝ) ^ 2 := by
            nlinarith only [show (6 : ℝ) ≤ deg by exact_mod_cast hdeg6]
          nlinarith only [hsq, hlogdeg_gt]
  have hlog_2s : 2 * (s : ℝ) * Real.log 2 ≤ 16 * (deg : ℝ) ^ 2 * Real.log deg := by
    nlinarith only [hs_le, hlog2, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), hdeg_pos, hlogdeg_gt]
  have hsum_deg : 10 * (deg : ℝ) + 1120 * (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 +
      5 * (deg : ℝ) ^ 2 * Real.log deg + 16 * (deg : ℝ) ^ 2 * Real.log deg ≤
      1200 * (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 := by
    have h6 : (6 : ℝ) ≤ deg := by exact_mod_cast hdeg6
    have hd2 : (1 : ℝ) ≤ (deg : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have hd3 : (1 : ℝ) ≤ (deg : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hl1 : (1 : ℝ) ≤ Real.log deg := hlogdeg_gt.le
    have hl2 : (1 : ℝ) ≤ (Real.log deg) ^ 2 := one_le_pow₀ hl1
    have h1 : (deg : ℝ) ≤ (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hd3 hl2) hdeg_pos.le
      linarith [show (deg : ℝ) * ((deg : ℝ) ^ 3 * (Real.log deg) ^ 2) = (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 by ring]
    have h2 : (deg : ℝ) ^ 2 * Real.log deg ≤ (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hd2 hl1)
        (mul_nonneg (sq_nonneg (deg : ℝ)) (zero_le_one.trans hl1))
      linarith [show (deg : ℝ) ^ 2 * Real.log deg * ((deg : ℝ) ^ 2 * Real.log deg) =
        (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 by ring]
    linarith only [h1, h2]
  have hdeg4_le : 1200 * (deg : ℝ) ^ 4 * (Real.log deg) ^ 2 ≤ (1 / 36 : ℝ) * Real.log M := by
    have h4 : (deg : ℝ) ^ 4 ≤ (3 * (lam + 2)) ^ 4 := pow_le_pow_left₀ hdeg_pos.le hdeg_le_lam 4
    have h2 : (Real.log deg) ^ 2 ≤ (3 * Real.log (lam + 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogdeg_le 2
    have hprod := mul_le_mul h4 h2 (sq_nonneg _) (by positivity)
    have hnum : 1200 * ((3 * (lam + 2)) ^ 4 * (3 * Real.log (lam + 2)) ^ 2) =
        874800 * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2 := by ring
    have hbig : 36 * (874800 * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2) ≤
        (4e7 : ℝ) * (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (lam + 2) ^ 4 * (Real.log (lam + 2)) ^ 2 := by positivity
      linarith only [hnn]
    linarith only [hprod, hnum, hbig, hcond]
  have hLHS_exp : (2 : ℝ) ^ (2 * j + 8) * vmvtConst deg r_v * (8 * Real.pi * deg) ^ deg * (2 : ℝ) ^ (2 * s) ≤
      Real.exp ((2 * j + 8 : ℝ) * Real.log 2 +
        20 * ((r_v : ℝ) + 1) * ((deg : ℝ) ^ 2 * ((r_v : ℝ) + 1) + (deg : ℝ) ^ 3 * Real.log deg) +
        (deg : ℝ) * Real.log (8 * Real.pi * deg) + 2 * (s : ℝ) * Real.log 2) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have hA : (2 : ℝ) ^ (2 * j + 8) = Real.exp ((2 * j + 8 : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (2 * j + 8)), Real.log_pow]; push_cast; rfl
    have hB : (8 * Real.pi * deg) ^ deg = Real.exp ((deg : ℝ) * Real.log (8 * Real.pi * deg)) := by
      rw [← Real.exp_log (pow_pos (by positivity) deg), Real.log_pow]
    have hC : (2 : ℝ) ^ (2 * s) = Real.exp (2 * (s : ℝ) * Real.log 2) := by
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) (2 * s)), Real.log_pow]; push_cast; rfl
    rw [← hA, ← hB, ← hC]
    gcongr
  rw [Real.rpow_def_of_pos hMpos]
  exact hLHS_exp.trans (Real.exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 800000 in
/-- **Vinogradov–Korobov exponential sum bound** on dyadic progressions:
for `M = H / k ≥ 16`, `|u| ≥ M^(1/2)`, and `C₀ (λ + 2)^4 (log(λ + 2))^2 ≤ log M`
(where `λ = log |u| / log M`),
`H⁻¹ ‖∑_{m ∈ Icc A B} (k m + r)^{i u}‖ ≤ 8 exp(- c₀ (log M)^3 / ((log |u|)^2 log(2 + λ)))`. -/
theorem norm_sum_Icc_cpow_vk :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      ∀ {H : ℝ} {k r A B : ℕ} {u : ℝ},
        1 ≤ k → 16 ≤ H / k → A ≤ B → H ≤ (k : ℝ) * A + r → (k : ℝ) * B + r ≤ 2 * H →
        (H / k) ^ (1 / 2 : ℝ) ≤ |u| →
        C₀ * (Real.log |u| / Real.log (H / k) + 2) ^ 4 *
          (Real.log (Real.log |u| / Real.log (H / k) + 2)) ^ 2 ≤ Real.log (H / k) →
        H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤
          8 * Real.exp (-c₀ * (Real.log (H / k)) ^ 3 /
            ((Real.log |u|) ^ 2 * Real.log (2 + Real.log |u| / Real.log (H / k)))) := by
  refine ⟨4e7, 1 / 200000, by norm_num, by norm_num, ?_⟩
  intro H k r A B u hk hM hAB hlo hhi hu_lo hcond
  -- WLOG `u > 0` by conjugation.
  suffices hpos : ∀ {v : ℝ}, (H / k) ^ (1 / 2 : ℝ) ≤ v →
      (4e7 : ℝ) * (Real.log v / Real.log (H / k) + 2) ^ 4 *
        (Real.log (Real.log v / Real.log (H / k) + 2)) ^ 2 ≤ Real.log (H / k) →
      H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ ≤
        8 * Real.exp (-(1 / 200000 : ℝ) * (Real.log (H / k)) ^ 3 /
          ((Real.log v) ^ 2 * Real.log (2 + Real.log v / Real.log (H / k)))) by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu_lo hcond ⊢; exact hpos hu_lo hcond
    · rw [abs_of_neg hu0] at hu_lo hcond ⊢
      have hneg := hpos hu_lo hcond
      have hconj : ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ (((-u : ℝ) : ℂ) * I)‖ =
          ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ := by
        have hmap : ∀ w : ℝ, ∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((w : ℂ) * I) =
            ∑ n ∈ (Finset.Icc A B).image (fun m => k * m + r), (n : ℂ) ^ ((w : ℂ) * I) := fun w =>
          (sum_image (f := fun n : ℕ => (n : ℂ) ^ ((w : ℂ) * I))
            fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel h)).symm
        rw [hmap (-u), hmap u, norm_sum_cpow_neg]
      rwa [hconj] at hneg
  intro v hv_lo hcond
  set M : ℝ := H / k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hMpos : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have hHpos : 0 < H := by have : M * k = H := div_mul_cancel₀ H hkpos.ne'; nlinarith
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hMpos _) hv_lo
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hBA : (B : ℝ) - (A : ℝ) ≤ M := (le_div_iff₀ hkpos).mpr (by linarith)
  have hBA1 : ((Finset.Icc A B).card : ℝ) ≤ 2 * M := by
    rw [Nat.card_Icc]
    have : ((B + 1 - A : ℕ) : ℝ) = (B : ℝ) - A + 1 := by
      have : B + 1 - A = B - A + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_sub hAB, Nat.cast_one]
    linarith
  have hkM : H⁻¹ ≤ M⁻¹ := inv_anti₀ hMpos (div_le_self hHpos.le (by exact_mod_cast hk))
  -- Parameters `λ, j, deg, r_v, s, P, η`.
  set lam : ℝ := Real.log v / Real.log M
  have hlam_ge : (1 / 2 : ℝ) ≤ lam := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hMpos _) hv_lo
    rw [Real.log_rpow hMpos] at h1
    exact (le_div_iff₀ hlogM_pos).mpr (by linarith)
  have hlogv_pos : 0 < Real.log v := by have := (le_div_iff₀ hlogM_pos).mp hlam_ge; nlinarith
  set j : ℕ := ⌊lam + 1 / 2⌋₊
  have hj1 : 1 ≤ j := Nat.le_floor (by linarith)
  have hj_le : (j : ℝ) ≤ lam + 1 / 2 := Nat.floor_le (by linarith)
  have hj_gt : lam - 1 / 2 < (j : ℝ) := by linarith [Nat.lt_floor_add_one (lam + 1 / 2)]
  have hv_ge_Mj : M ^ ((j : ℝ) - 1 / 2) ≤ v := by
    rw [← Real.exp_log hvpos, Real.rpow_def_of_pos hMpos]
    exact Real.exp_le_exp.mpr (by
      have : Real.log v = lam * Real.log M := (div_mul_cancel₀ _ hlogM_pos.ne').symm
      nlinarith)
  have hv_le_Mj : v ≤ M ^ ((j : ℝ) + 1 / 2) := by
    rw [← Real.exp_log hvpos, Real.rpow_def_of_pos hMpos]
    exact Real.exp_le_exp.mpr (by
      have : Real.log v = lam * Real.log M := (div_mul_cancel₀ _ hlogM_pos.ne').symm
      nlinarith)
  set deg : ℕ := 3 * j + 3
  have hdeg6 : 6 ≤ deg := by omega
  have hdeg2 : 2 ≤ deg := by omega
  have hdeg_pos : (0 : ℝ) < deg := by exact_mod_cast (by omega : 0 < deg)
  have hlogdeg_gt : (1 : ℝ) < Real.log deg := by
    have h6 : Real.exp 1 < 6 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 6 := Real.log_lt_log (Real.exp_pos 1) h6
      _ ≤ Real.log deg := Real.log_le_log (by norm_num) (by exact_mod_cast hdeg6)
  set r_v : ℕ := ⌈3 * (deg : ℝ) * Real.log deg⌉₊ + 2 * deg
  set s : ℕ := deg ^ 2 + deg * r_v
  have hs_ge : 36 ≤ s := by
    have : 36 ≤ deg ^ 2 := by nlinarith
    omega
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  -- `P = ⌊M^(2/3)⌋₊`
  set P : ℕ := ⌊M ^ (2 / 3 : ℝ)⌋₊
  have hM23_ge : (4 : ℝ) ≤ M ^ (2 / 3 : ℝ) := by
    calc (4 : ℝ) = (8 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ ≤ M ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hP4 : 4 ≤ P := Nat.le_floor hM23_ge
  have hP1 : 1 ≤ P := by omega
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hP_le : (P : ℝ) ≤ M ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hP_lo : M ^ (2 / 3 : ℝ) / 2 ≤ (P : ℝ) := by linarith [Nat.lt_floor_add_one (M ^ (2 / 3 : ℝ))]
  have hPM_le : (P : ℝ) / M ≤ M ^ (-(1 / 3 : ℝ)) := by
    calc (P : ℝ) / M ≤ M ^ (2 / 3 : ℝ) / M := div_le_div_of_nonneg_right hP_le hMpos.le
      _ = M ^ (-(1 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hMpos]; norm_num
  have hM13_le : M ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    calc M ^ (-(1 / 3 : ℝ)) ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      _ = 1 / 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  -- `η = M ^ (-(1 / (36 * s)))`
  set η : ℝ := M ^ (-(1 / (36 * (s : ℝ))))
  have hη0 : 0 < η := Real.rpow_pos_of_pos hMpos _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1.le (neg_nonpos.mpr (by positivity))
  -- Step 1: Shift averaging and Taylor approximation to polynomial exponential sum `W (α m)`.
  let α : ℕ → Fin deg → ℝ := fun m l =>
    (-1 : ℝ) ^ l.1 * v / (2 * Real.pi * (l.1 + 1)) * ((k : ℝ) / ((k : ℝ) * m + r)) ^ (l.1 + 1)
  let W : (Fin deg → ℝ) → ℂ := fun β =>
    ∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (∑ l : Fin deg, β l * (x : ℝ) ^ (l.1 + 1))
  have hshift := shift_avg_norm_le hAB hP1
    (fun m => ((k * m + r : ℕ) : ℂ) ^ ((v : ℂ) * I)) (fun m => norm_natCast_cpow_I_mul_le v _)
  have hinner_approx : ∀ m ∈ Finset.Icc A B,
      ‖∑ x ∈ Finset.Icc (1 : ℕ) P, ((k * (m + x) + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ ≤
        ‖W (α m)‖ + (P : ℝ) * M ^ (-(5 / 6 : ℝ)) := fun m hm => by
    have hm_pos : H ≤ (k : ℝ) * m + r := by nlinarith [show (A : ℝ) ≤ m by exact_mod_cast (mem_Icc.mp hm).1]
    have ha_pos : 0 < (k : ℝ) * m + r := lt_of_lt_of_le hHpos hm_pos
    -- Factor out `(k * m + r)^(v * I)` of norm 1.
    have hfact : ‖∑ x ∈ Finset.Icc (1 : ℕ) P, ((k * (m + x) + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ =
        ‖∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
          e (v / (2 * Real.pi) * Real.log (1 + (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r)))‖ := by
      have hmap : Finset.Icc (1 : ℤ) (P : ℤ) = (Finset.Icc (1 : ℕ) P).image (fun x : ℕ => (x : ℤ)) := by
        ext z; simp only [mem_Icc, mem_image]
        exact ⟨fun ⟨h1, h2⟩ => ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩,
          fun ⟨x, ⟨h1, h2⟩, h3⟩ => by omega⟩
      rw [hmap, sum_image (g := fun x : ℕ => (x : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
      have hmul : ∑ x ∈ Finset.Icc (1 : ℕ) P, ((k * (m + x) + r : ℕ) : ℂ) ^ ((v : ℂ) * I) =
          (((k : ℝ) * m + r : ℝ) : ℂ) ^ ((v : ℂ) * I) *
            ∑ x ∈ Finset.Icc (1 : ℕ) P,
              e (v / (2 * Real.pi) * Real.log (1 + (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r))) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have hxpos : (0 : ℝ) < x := by exact_mod_cast (mem_Icc.mp hx).1
        have harg : (k : ℝ) * (m + x) + r = ((k : ℝ) * m + r) * (1 + (k : ℝ) * x / ((k : ℝ) * m + r)) := by
          field_simp; ring
        have hpos_sum : 0 < (k : ℝ) * (m + x) + r := by nlinarith only [ha_pos, hkpos, hxpos]
        have hpos_rat : 0 < 1 + (k : ℝ) * x / ((k : ℝ) * m + r) := by positivity
        rw [show ((k * (m + x) + r : ℕ) : ℂ) = (((k : ℝ) * (m + x) + r : ℝ) : ℂ) by push_cast; rfl,
          ofReal_cpow_I_mul_eq_e hpos_sum v, ofReal_cpow_I_mul_eq_e ha_pos v, e_mul_e]
        congr 1
        rw [harg, Real.log_mul ha_pos.ne' hpos_rat.ne']; ring
      rw [hmul, norm_mul, norm_ofReal_cpow_I_mul ha_pos v, one_mul]
      refine congrArg norm (sum_congr rfl fun x _ => by simp)
    rw [hfact]
    have hdiff : ‖(∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
          e (v / (2 * Real.pi) * Real.log (1 + (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r)))) - W (α m)‖ ≤
        (P : ℝ) * M ^ (-(5 / 6 : ℝ)) := by
      simp only [W, ← sum_sub_distrib]
      have hterm : ∀ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
          ‖e (v / (2 * Real.pi) * Real.log (1 + (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r))) -
            e (∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1))‖ ≤ M ^ (-(5 / 6 : ℝ)) := fun x hx => by
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by linarith [(mem_Icc.mp hx).1] : (0 : ℤ) ≤ x)
        have hxP : (x : ℝ) ≤ (P : ℝ) := by exact_mod_cast (mem_Icc.mp hx).2
        set t : ℝ := (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r)
        have ht0 : 0 ≤ t := by positivity
        have ht_le : t ≤ M ^ (-(1 / 3 : ℝ)) := by
          calc t ≤ (k : ℝ) * (P : ℝ) / H :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxP hkpos.le) hHpos hm_pos
            _ = (P : ℝ) / M := by simp only [M]; field_simp
            _ ≤ M ^ (-(1 / 3 : ℝ)) := hPM_le
        have hsum_eq : ∑ l : Fin deg, α m l * (x : ℝ) ^ (l.1 + 1) =
            v / (2 * Real.pi) * ∑ l ∈ Finset.range deg, (-1 : ℝ) ^ l * t ^ (l + 1) / (l + 1) := by
          simp only [α]
          rw [Fin.sum_univ_eq_sum_range (fun l =>
            (-1 : ℝ) ^ l * v / (2 * Real.pi * ((l : ℝ) + 1)) * ((k : ℝ) / ((k : ℝ) * m + r)) ^ (l + 1) * (x : ℝ) ^ (l + 1)) deg,
            Finset.mul_sum]
          refine sum_congr rfl fun l _ => ?_
          simp only [t, div_pow, mul_pow]; field_simp
        rw [hsum_eq]
        refine (norm_e_sub_le _ _).trans ?_
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < v / (2 * Real.pi))]
        have hpi_cancel : 2 * Real.pi * (v / (2 * Real.pi)) = v := by field_simp
        rw [← mul_assoc, hpi_cancel]
        have herr := log_one_add_taylor_err ht0 (ht_le.trans hM13_le) deg
        have hpow_le : t ^ (deg + 1) ≤ M ^ (-((deg + 1 : ℝ) / 3)) := by
          calc t ^ (deg + 1) ≤ (M ^ (-(1 / 3 : ℝ))) ^ (deg + 1) := pow_le_pow_left₀ ht0 ht_le _
            _ = M ^ (-((deg + 1 : ℝ) / 3)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; congr 1; push_cast; ring
        calc v * _ ≤ M ^ ((j : ℝ) + 1 / 2) * M ^ (-((deg + 1 : ℝ) / 3)) :=
              mul_le_mul hv_le_Mj (herr.trans hpow_le) (abs_nonneg _) (by positivity)
          _ = M ^ (-(5 / 6 : ℝ)) := by
              rw [← Real.rpow_add hMpos]; congr 1
              simp only [deg]; push_cast; ring
      calc _ ≤ ∑ _x ∈ Finset.Icc (1 : ℤ) (P : ℤ), M ^ (-(5 / 6 : ℝ)) := (norm_sum_le _ _).trans (sum_le_sum hterm)
        _ = (P : ℝ) * M ^ (-(5 / 6 : ℝ)) := by
            rw [sum_const, Int.card_Icc, show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Int.toNat_natCast, nsmul_eq_mul]
    have htri := norm_sub_norm_le
      (∑ x ∈ Finset.Icc (1 : ℤ) (P : ℤ),
        e (v / (2 * Real.pi) * Real.log (1 + (k : ℝ) * (x : ℝ) / ((k : ℝ) * m + r)))) (W (α m))
    linarith
  -- Step 2: Threshold split at `η * P` and apply `vk_double_count_bound` on coordinate `l₀ = j - 1`.
  let G := (Finset.Icc A B).filter (fun m => η * (P : ℝ) ≤ ‖W (α m)‖)
  have hG_le : (G.card : ℝ) ≤ M * η := by
    classical
    let l₀ : Fin deg := ⟨j - 1, by omega⟩
    have hl0_val : l₀.1 + 1 = j := by simp only [l₀]; omega
    have hsp := alpha_j_spacing hk hj1 hHpos hvpos hlo hhi
    set δ₀ : ℝ := η / (8 * Real.pi * deg * (P : ℝ) ^ (l₀.1 + 1))
    have hδ0_le : δ₀ ≤ ((P : ℝ) ^ j)⁻¹ := by
      simp only [δ₀, hl0_val]
      have hden : η ≤ 8 * Real.pi * deg := by
        have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith [show (6 : ℝ) ≤ deg by exact_mod_cast hdeg6]
      calc η / (8 * Real.pi * deg * (P : ℝ) ^ j)
          = (η / (8 * Real.pi * deg)) * ((P : ℝ) ^ j)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]; rfl
        _ ≤ 1 * ((P : ℝ) ^ j)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hden) (by positivity)
        _ = ((P : ℝ) ^ j)⁻¹ := one_mul _
    have hδ0_le_half : 2 * δ₀ ≤ 1 := by
      have h1 : (2 : ℝ) ≤ (P : ℝ) ^ j := by
        calc (2 : ℝ) ≤ (4 : ℝ) ^ 1 := by norm_num
          _ ≤ (P : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP4) 1
          _ ≤ (P : ℝ) ^ j := pow_le_pow_right₀ (by exact_mod_cast hP1) hj1
      have : δ₀ ≤ 1 / 2 := hδ0_le.trans ((inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith))
      linarith
    set K : ℝ := (2 : ℝ) ^ (2 * j + 8) * M ^ (5 / 6 : ℝ)
    have hoverlap : ∀ y : ℝ,
        (((Finset.Icc A B).filter (fun m => ∃ n : ℤ, |α m l₀ - (y + n)| ≤ δ₀)).card : ℝ) ≤ K := fun y => by
      have hα_eq : ∀ m : ℕ, α m l₀ =
          (-1 : ℝ) ^ (j - 1) * v / (2 * Real.pi * j) * ((k : ℝ) / ((k : ℝ) * m + r)) ^ j := fun m => by
        have hj_sub : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj1, Nat.cast_one]; ring
        simp only [α, l₀, hl0_val, hj_sub]
      set Δ := v / (2 * Real.pi * (2 : ℝ) ^ (j + 1) * M ^ (j + 1))
      set Δ' := v / (2 * Real.pi * M ^ (j + 1))
      have hΔ : 0 < Δ := by positivity
      have hΔ' : 0 ≤ Δ' := by positivity
      have hcnt := mod_one_overlap_card_le hAB (fun m => α m l₀) (Δ := Δ) (Δ' := Δ') hΔ hΔ' (by positivity : 0 < δ₀) y
        (by simp_rw [hα_eq]; exact hsp.1) (by simp_rw [hα_eq]; exact hsp.2)
      have h1 : 2 * Δ' * ((B : ℝ) - A) + 2 * δ₀ + 1 ≤ 2 * (Δ' * M + 1) := by
        have : Δ' * ((B : ℝ) - A) ≤ Δ' * M := mul_le_mul_of_nonneg_left hBA hΔ'
        linarith
      have hprod_exp : 2 * (Δ' * M + 1) * (2 * δ₀ / Δ + 1) =
          4 * (Δ' / Δ) * M * δ₀ + 2 * Δ' * M + 4 * δ₀ / Δ + 2 := by ring
      have hratio : Δ' / Δ = (2 : ℝ) ^ (j + 1) := by simp only [Δ, Δ']; field_simp
      have hPj_lo : M ^ (2 * (j : ℝ) / 3) / (2 : ℝ) ^ j ≤ (P : ℝ) ^ j := by
        calc M ^ (2 * (j : ℝ) / 3) / (2 : ℝ) ^ j = (M ^ (2 / 3 : ℝ) / 2) ^ j := by
              rw [div_pow, ← Real.rpow_natCast (M ^ (2 / 3 : ℝ)) j, ← Real.rpow_mul hMpos.le]
              congr 2; ring
          _ ≤ (P : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hP_lo j
      have hinvPj : ((P : ℝ) ^ j)⁻¹ ≤ (2 : ℝ) ^ j * M ^ (-(2 * (j : ℝ) / 3)) := by
        rw [Real.rpow_neg hMpos.le, ← div_eq_mul_inv]
        exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by
          rw [inv_div]; exact hPj_lo)
      have hM_56 : ∀ e : ℝ, e ≤ 5 / 6 → M ^ e ≤ M ^ (5 / 6 : ℝ) := fun e he =>
        Real.rpow_le_rpow_of_exponent_le hM1.le he
      have ht1 : 4 * (Δ' / Δ) * M * δ₀ ≤ (2 : ℝ) ^ (2 * j + 3) * M ^ (5 / 6 : ℝ) := by
        rw [hratio]
        have h2p : (4 : ℝ) * (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ j = (2 : ℝ) ^ (2 * j + 3) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
        calc 4 * (2 : ℝ) ^ (j + 1) * M * δ₀
            ≤ 4 * (2 : ℝ) ^ (j + 1) * M * ((2 : ℝ) ^ j * M ^ (-(2 * (j : ℝ) / 3))) :=
              mul_le_mul_of_nonneg_left (hδ0_le.trans hinvPj) (by positivity)
          _ = (2 : ℝ) ^ (2 * j + 3) * (M ^ (1 : ℝ) * M ^ (-(2 * (j : ℝ) / 3))) := by
              rw [Real.rpow_one]; linear_combination h2p * (M * M ^ (-(2 * (j : ℝ) / 3)))
          _ = (2 : ℝ) ^ (2 * j + 3) * M ^ (1 - 2 * (j : ℝ) / 3) := by
              rw [← Real.rpow_add hMpos, show (1 : ℝ) + -(2 * (j : ℝ) / 3) = 1 - 2 * (j : ℝ) / 3 by ring]
          _ ≤ (2 : ℝ) ^ (2 * j + 3) * M ^ (5 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_left (hM_56 _ (by linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1])) (by positivity)
      have ht2 : 2 * Δ' * M ≤ M ^ (5 / 6 : ℝ) := by
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        calc 2 * Δ' * M = v / (Real.pi * M ^ j) := by simp only [Δ']; rw [pow_succ]; field_simp
          _ ≤ M ^ ((j : ℝ) + 1 / 2) / (1 * M ^ j) :=
              div_le_div₀ (by positivity) hv_le_Mj (by positivity) (mul_le_mul_of_nonneg_right hpi (by positivity))
          _ = M ^ (1 / 2 : ℝ) := by
              rw [one_mul, ← Real.rpow_natCast M j, ← Real.rpow_sub hMpos]; congr 1; ring
          _ ≤ M ^ (5 / 6 : ℝ) := hM_56 _ (by norm_num)
      have ht3 : 4 * δ₀ / Δ ≤ (2 : ℝ) ^ (2 * j + 7) * M ^ (5 / 6 : ℝ) := by
        have h8pi : 8 * Real.pi ≤ 32 := by linarith [Real.pi_lt_four]
        have h2p : (32 : ℝ) * (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ j = (2 : ℝ) ^ (2 * j + 6) := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
        calc 4 * δ₀ / Δ = (8 * Real.pi * (2 : ℝ) ^ (j + 1) * M ^ (j + 1) / v) * δ₀ := by
              simp only [Δ]; field_simp; ring
          _ ≤ (32 * (2 : ℝ) ^ (j + 1) * M ^ (j + 1) / M ^ ((j : ℝ) - 1 / 2)) *
                ((2 : ℝ) ^ j * M ^ (-(2 * (j : ℝ) / 3))) := by
              refine mul_le_mul ?_ (hδ0_le.trans hinvPj) (by positivity) (by positivity)
              have hnum_le : 8 * Real.pi * (2 : ℝ) ^ (j + 1) * M ^ (j + 1) ≤
                  32 * (2 : ℝ) ^ (j + 1) * M ^ (j + 1) := by
                have hpos2M : 0 ≤ (2 : ℝ) ^ (j + 1) * M ^ (j + 1) := by positivity
                nlinarith only [h8pi, hpos2M]
              exact div_le_div₀ (by positivity) hnum_le (by positivity) hv_ge_Mj
          _ = (2 : ℝ) ^ (2 * j + 6) * (M ^ ((j : ℝ) + 1) * (M ^ ((j : ℝ) - 1 / 2))⁻¹ * M ^ (-(2 * (j : ℝ) / 3))) := by
              rw [← Real.rpow_natCast M (j + 1), Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
              linear_combination h2p * (M ^ ((j : ℝ) + 1) * (M ^ ((j : ℝ) - 1 / 2))⁻¹ * M ^ (-(2 * (j : ℝ) / 3)))
          _ = (2 : ℝ) ^ (2 * j + 6) * M ^ (3 / 2 - 2 * (j : ℝ) / 3) := by
              rw [← Real.rpow_neg hMpos.le, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
              congr 2; ring
          _ ≤ (2 : ℝ) ^ (2 * j + 7) * M ^ (5 / 6 : ℝ) := by
              have hpow2 : (2 : ℝ) ^ (2 * j + 6) ≤ (2 : ℝ) ^ (2 * j + 7) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hMle := hM_56 (3 / 2 - 2 * (j : ℝ) / 3) (by linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1])
              exact mul_le_mul hpow2 hMle (by positivity) (by positivity)
      have ht4 : (2 : ℝ) ≤ 2 * M ^ (5 / 6 : ℝ) := by
        have := Real.one_le_rpow hM1.le (by norm_num : (0 : ℝ) ≤ 5 / 6); linarith
      have hsum4 : 4 * (Δ' / Δ) * M * δ₀ + 2 * Δ' * M + 4 * δ₀ / Δ + 2 ≤ K := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j + 3) := one_le_pow₀ (by norm_num)
        have h2j7 : (2 : ℝ) ^ (2 * j + 7) = 16 * (2 : ℝ) ^ (2 * j + 3) := by
          rw [show 2 * j + 7 = (2 * j + 3) + 4 by omega, pow_add]; ring
        have h2j8 : (2 : ℝ) ^ (2 * j + 8) = 32 * (2 : ℝ) ^ (2 * j + 3) := by
          rw [show 2 * j + 8 = (2 * j + 3) + 5 by omega, pow_add]; ring
        have hM56_pos : 0 < M ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hMpos _
        simp only [K]
        nlinarith only [ht1, ht2, ht3, ht4, h2j, h2j7, h2j8, hM56_pos]
      exact hcnt.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by linarith only [hprod_exp, hsum4]))
    have hdc := vk_double_count_bound (r_v := r_v) hdeg2 hP1 hAB hη0 hη1 (by positivity : 0 ≤ K) α l₀ hoverlap
    -- Show `delta deg r_v ≤ 1 / 12`, so `P^(delta deg r_v) ≤ M^(1/18)`.
    have hdelta_pair := vk_delta_le hdeg6
    have hPdelta : (P : ℝ) ^ (delta deg r_v) ≤ M ^ (1 / 18 : ℝ) := by
      calc (P : ℝ) ^ (delta deg r_v) ≤ (M ^ (2 / 3 : ℝ)) ^ (delta deg r_v) :=
            Real.rpow_le_rpow hPpos.le hP_le hdelta_pair.1
        _ = M ^ (2 / 3 * delta deg r_v) := by rw [← Real.rpow_mul hMpos.le]
        _ ≤ M ^ (1 / 18 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith [hdelta_pair.2])
    -- Bound the constant factor `2^(2j+8) * vmvtConst * (8π deg)^deg * 2^(2s) ≤ M^(1/36)`.
    have hconst_le := vk_const_le_rpow hM hlam_ge hj1 hj_le hcond
    -- Combine `hdc`, `hPdelta`, `hconst_le`, and `η ^ (-(2s + deg + 1)) ≤ M^(1/12)`!
    have hη_pow : η⁻¹ ^ (deg + 2 * s + 1) ≤ M ^ (1 / 12 : ℝ) := by
      have hdeg_s : (deg : ℝ) + 2 * (s : ℝ) + 1 ≤ 3 * (s : ℝ) := by
        have : deg + 1 ≤ s := by
          have : deg + 1 ≤ deg ^ 2 := by nlinarith
          omega
        have : (deg : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
        linarith
      calc η⁻¹ ^ (deg + 2 * s + 1)
          = (M ^ (1 / (36 * (s : ℝ)))) ^ (deg + 2 * s + 1) := by
              simp only [η]; rw [Real.rpow_neg hMpos.le, inv_inv]
        _ = M ^ (((deg : ℝ) + 2 * (s : ℝ) + 1) / (36 * (s : ℝ))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
              congr 1; push_cast; ring
        _ ≤ M ^ (1 / 12 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hM1.le ?_
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrewrite : K * vmvtConst deg r_v * (P : ℝ) ^ (delta deg r_v) *
        (8 * Real.pi * deg / η) ^ deg * (2 / η) ^ (2 * s) =
        M ^ (5 / 6 : ℝ) * (P : ℝ) ^ (delta deg r_v) *
          ((2 : ℝ) ^ (2 * j + 8) * vmvtConst deg r_v * (8 * Real.pi * deg) ^ deg * (2 : ℝ) ^ (2 * s)) *
          (η⁻¹ ^ (deg + 2 * s + 1) * η) := by
      have hη_ne : η ≠ 0 := hη0.ne'
      simp only [K, div_eq_mul_inv, mul_pow, pow_add, pow_one]
      field_simp
    calc (G.card : ℝ)
        ≤ M ^ (5 / 6 : ℝ) * (P : ℝ) ^ (delta deg r_v) *
            ((2 : ℝ) ^ (2 * j + 8) * vmvtConst deg r_v * (8 * Real.pi * deg) ^ deg * (2 : ℝ) ^ (2 * s)) *
            (η⁻¹ ^ (deg + 2 * s + 1) * η) := by rw [← hrewrite]; exact hdc
      _ ≤ M ^ (5 / 6 : ℝ) * M ^ (1 / 18 : ℝ) * M ^ (1 / 36 : ℝ) * (M ^ (1 / 12 : ℝ) * η) := by
            dsimp only at hconst_le
            have h1 := mul_le_mul_of_nonneg_left hPdelta (Real.rpow_nonneg hMpos.le (5 / 6 : ℝ))
            have h2 : M ^ (5 / 6 : ℝ) * (P : ℝ) ^ (delta deg r_v) *
                ((2 : ℝ) ^ (2 * j + 8) * vmvtConst deg r_v * (8 * Real.pi * deg) ^ deg * (2 : ℝ) ^ (2 * s)) ≤
                M ^ (5 / 6 : ℝ) * M ^ (1 / 18 : ℝ) * M ^ (1 / 36 : ℝ) :=
              (mul_le_mul_of_nonneg_left hconst_le (by positivity)).trans
                (mul_le_mul_of_nonneg_right h1 (by positivity))
            have h3 := mul_le_mul_of_nonneg_right hη_pow hη0.le
            exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
              (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = (M ^ (5 / 6 : ℝ) * M ^ (1 / 18 : ℝ) * M ^ (1 / 36 : ℝ) * M ^ (1 / 12 : ℝ)) * η := by ring
      _ = M * η := by
            rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
            norm_num
  -- Step 3: Sum `‖W (α m)‖` over `m ∈ G` and `m ∉ G`.
  have hsum_W : ∑ m ∈ Finset.Icc A B, ‖W (α m)‖ ≤ 3 * M * η * (P : ℝ) := by
    rw [← sum_filter_add_sum_filter_not (Finset.Icc A B) (fun m => η * (P : ℝ) ≤ ‖W (α m)‖)]
    have hW_triv : ∀ m : ℕ, ‖W (α m)‖ ≤ (P : ℝ) := fun m => by
      calc ‖W (α m)‖ ≤ ∑ _x ∈ Finset.Icc (1 : ℤ) (P : ℤ), (1 : ℝ) :=
            (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_e _).le)
        _ = (P : ℝ) := by
            rw [sum_const, Int.card_Icc, show (P : ℤ) + 1 - 1 = (P : ℤ) by ring, Int.toNat_natCast,
              nsmul_eq_mul, mul_one]
    have h1 : ∑ m ∈ G, ‖W (α m)‖ ≤ M * η * (P : ℝ) :=
      (sum_le_sum fun m _ => hW_triv m).trans (by
        rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hG_le hPpos.le)
    have h2 : ∑ m ∈ (Finset.Icc A B).filter (fun m => ¬ η * (P : ℝ) ≤ ‖W (α m)‖), ‖W (α m)‖ ≤
        2 * M * η * (P : ℝ) := by
      calc _ ≤ ∑ _m ∈ (Finset.Icc A B).filter (fun m => ¬ η * (P : ℝ) ≤ ‖W (α m)‖), (η * (P : ℝ)) :=
            sum_le_sum fun m hm => le_of_not_ge (mem_filter.mp hm).2
        _ = (((Finset.Icc A B).filter (fun m => ¬ η * (P : ℝ) ≤ ‖W (α m)‖)).card : ℝ) * (η * (P : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Icc A B).card : ℝ) * (η * (P : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
        _ ≤ (2 * M) * (η * (P : ℝ)) := mul_le_mul_of_nonneg_right hBA1 (by positivity)
        _ = 2 * M * η * (P : ℝ) := by ring
    linarith
  -- Step 4: Assemble all bounds and compare `η` with `exp(-c₀ (log M)^3 / ((log v)^2 log(2 + lam)))`!
  have hM13_le_η : M ^ (-(1 / 3 : ℝ)) ≤ η := by
    refine Real.rpow_le_rpow_of_exponent_le hM1.le ?_
    have : (3 : ℝ) ≤ 36 * (s : ℝ) := by linarith [show (36 : ℝ) ≤ s by exact_mod_cast hs_ge]
    have : 1 / (36 * (s : ℝ)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hM56_le_η : M ^ (-(5 / 6 : ℝ)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hM1.le (by norm_num : -(5 / 6 : ℝ) ≤ -(1 / 3 : ℝ))).trans hM13_le_η
  have hsum_tot : H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ ≤ 8 * η := by
    have hinner_sum : ∑ m ∈ Finset.Icc A B,
        ‖∑ x ∈ Finset.Icc (1 : ℕ) P, ((k * (m + x) + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ ≤
        3 * M * η * (P : ℝ) + 2 * M * (P : ℝ) * M ^ (-(5 / 6 : ℝ)) := by
      calc _ ≤ ∑ m ∈ Finset.Icc A B, (‖W (α m)‖ + (P : ℝ) * M ^ (-(5 / 6 : ℝ))) := sum_le_sum hinner_approx
        _ = (∑ m ∈ Finset.Icc A B, ‖W (α m)‖) + ((Finset.Icc A B).card : ℝ) * ((P : ℝ) * M ^ (-(5 / 6 : ℝ))) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ 3 * M * η * (P : ℝ) + (2 * M) * ((P : ℝ) * M ^ (-(5 / 6 : ℝ))) :=
            add_le_add hsum_W (mul_le_mul_of_nonneg_right hBA1 (by positivity))
        _ = 3 * M * η * (P : ℝ) + 2 * M * (P : ℝ) * M ^ (-(5 / 6 : ℝ)) := by ring
    have hS_le : ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖ ≤ 7 * M * η := by
      have h1 : (P : ℝ)⁻¹ * (3 * M * η * (P : ℝ) + 2 * M * (P : ℝ) * M ^ (-(5 / 6 : ℝ))) =
          3 * M * η + 2 * M * M ^ (-(5 / 6 : ℝ)) := by field_simp
      have h2P : 2 * (P : ℝ) ≤ 2 * M * M ^ (-(1 / 3 : ℝ)) := by
        calc 2 * (P : ℝ) = 2 * M * ((P : ℝ) / M) := by field_simp
          _ ≤ 2 * M * M ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hPM_le (by positivity)
      calc _ ≤ (P : ℝ)⁻¹ * (3 * M * η * (P : ℝ) + 2 * M * (P : ℝ) * M ^ (-(5 / 6 : ℝ))) + 2 * (P : ℝ) :=
            hshift.trans (add_le_add (mul_le_mul_of_nonneg_left hinner_sum (inv_nonneg.mpr hPpos.le)) le_rfl)
        _ = 3 * M * η + 2 * M * M ^ (-(5 / 6 : ℝ)) + 2 * (P : ℝ) := by rw [h1]
        _ ≤ 3 * M * η + 2 * M * η + 2 * M * η := by
            have := mul_le_mul_of_nonneg_left hM56_le_η (by positivity : 0 ≤ 2 * M)
            have := mul_le_mul_of_nonneg_left hM13_le_η (by positivity : 0 ≤ 2 * M)
            linarith
        _ = 7 * M * η := by ring
    calc H⁻¹ * ‖∑ m ∈ Finset.Icc A B, ((k * m + r : ℕ) : ℂ) ^ ((v : ℂ) * I)‖
        ≤ M⁻¹ * (7 * M * η) := mul_le_mul hkM hS_le (norm_nonneg _) (by positivity)
      _ = 7 * η := by field_simp
      _ ≤ 8 * η := by linarith
  -- Finally bound `36 * s ≤ 200000 * lam^2 * log (2 + lam)`.
  have hη_exp : η ≤ Real.exp (-(1 / 200000 : ℝ) * (Real.log M) ^ 3 /
      ((Real.log v) ^ 2 * Real.log (2 + lam))) := by
    have hdeg_lam : (deg : ℝ) ≤ 15 * lam := by
      have : (deg : ℝ) ≤ 3 * lam + 5 := by simp only [deg]; push_cast; linarith
      linarith
    have hlogdeg_le : Real.log deg ≤ 3 * Real.log (2 + lam) := by
      have hlam2_ge : (5 / 2 : ℝ) ≤ 2 + lam := by linarith
      have h3e : (3 : ℝ) ≤ Real.exp (2 * Real.log (2 + lam)) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_two]
        nlinarith only [hlam2_ge]
      have hlog3 : Real.log 3 ≤ 2 * Real.log (2 + lam) := by
        calc Real.log 3 ≤ Real.log (Real.exp (2 * Real.log (2 + lam))) := Real.log_le_log (by norm_num) h3e
          _ = 2 * Real.log (2 + lam) := Real.log_exp _
      have hdeg_3 : (deg : ℝ) ≤ 3 * (2 + lam) := by simp only [deg]; push_cast; linarith
      calc Real.log deg ≤ Real.log (3 * (2 + lam)) := Real.log_le_log hdeg_pos hdeg_3
        _ = Real.log 3 + Real.log (2 + lam) := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 3 * Real.log (2 + lam) := by linarith
    have hs_ub : (s : ℝ) ≤ 7 * (deg : ℝ) ^ 2 * Real.log deg := by
      have hceil : (⌈3 * (deg : ℝ) * Real.log deg⌉₊ : ℝ) < 3 * (deg : ℝ) * Real.log deg + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h6 : (6 : ℝ) ≤ deg := by exact_mod_cast hdeg6
      simp only [s, r_v]; push_cast; nlinarith
    have h36s_le : 36 * (s : ℝ) ≤ 200000 * lam ^ 2 * Real.log (2 + lam) := by
      have h1 : (deg : ℝ) ^ 2 ≤ (15 * lam) ^ 2 := pow_le_pow_left₀ hdeg_pos.le hdeg_lam 2
      have h2 := mul_le_mul h1 hlogdeg_le (by linarith) (by positivity)
      have h3 : (15 * lam) ^ 2 * (3 * Real.log (2 + lam)) = 675 * lam ^ 2 * Real.log (2 + lam) := by ring
      linarith
    have hlog2lam_pos : 0 < Real.log (2 + lam) := Real.log_pos (by linarith)
    rw [show η = Real.exp (-(Real.log M / (36 * (s : ℝ)))) by
      simp only [η]; rw [Real.rpow_def_of_pos hMpos]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hlam_sq : lam ^ 2 = (Real.log v) ^ 2 / (Real.log M) ^ 2 := div_pow _ _ 2
    have hdiv_le : (1 / 200000 : ℝ) * (Real.log M) ^ 3 / ((Real.log v) ^ 2 * Real.log (2 + lam)) ≤
        Real.log M / (36 * (s : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h36s_le (pow_nonneg hlogM_pos.le 3)
      rw [hlam_sq] at hmul
      have hcancel : (Real.log M) ^ 3 * (200000 * ((Real.log v) ^ 2 / (Real.log M) ^ 2) * Real.log (2 + lam)) =
          200000 * (Real.log M * ((Real.log v) ^ 2 * Real.log (2 + lam))) := by field_simp
      rw [hcancel] at hmul
      linarith
    rw [show -(1 / 200000 : ℝ) * (Real.log M) ^ 3 / ((Real.log v) ^ 2 * Real.log (2 + lam)) =
      -((1 / 200000 : ℝ) * (Real.log M) ^ 3 / ((Real.log v) ^ 2 * Real.log (2 + lam))) by ring]
    linarith only [hdiv_le]
  exact hsum_tot.trans (mul_le_mul_of_nonneg_left hη_exp (by norm_num))

end VinogradovKorobov

end Erdos408.Analytic.VKExpSum
