module

public import Mathlib.Analysis.MeanInequalities
public import Erdos821.S34.Core
public import Erdos821.S34.BilinearBlocks

@[expose] public section

namespace Erdos821.S34.Proofs

/-- The fraction of cardinality-j subsets containing m probes and omitting ell
coordinates. All divisions are real divisions. -/
theorem hoeffding_fraction (M m ell j : ℕ) (hml : m + ell ≤ M)
    (hmj : m ≤ j) (hje : j + ell ≤ M) :
    (Nat.choose (M - m - ell) <| j - m : ℝ) / Nat.choose M j =
      (Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell /
        Nat.descFactorial M (m + ell) := by
  have hjM : j ≤ M := by omega
  have he : ell ≤ M - j := by omega
  have hsub : j - m ≤ M - m - ell := by omega
  have hdiff : M - m - ell - (j - m) = M - j - ell := by omega
  have hdiff' : M - (m + ell) = M - m - ell := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hsub
  rw [hdiff] at hc
  have hM := Nat.factorial_mul_descFactorial hml
  rw [hdiff'] at hM
  have hj := Nat.factorial_mul_descFactorial hmj
  have hl := Nat.factorial_mul_descFactorial he
  have hcM := Nat.choose_mul_factorial_mul_factorial hjM
  have hcross :
      Nat.choose (M - m - ell) (j - m) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    apply Nat.mul_right_cancel
      <| Nat.mul_pos (Nat.factorial_pos <| j - m) <| Nat.factorial_pos <| M - j - ell
    calc
      _ = Nat.descFactorial M (m + ell) *
          (Nat.choose (M - m - ell) (j - m) *
            Nat.factorial (j - m) * Nat.factorial (M - j - ell)) := by ring
      _ = Nat.descFactorial M (m + ell) * Nat.factorial (M - m - ell) := by rw [hc]
      _ = Nat.factorial M := by simpa [Nat.mul_comm] using hM
      _ = Nat.choose M j * (Nat.factorial (j - m) * Nat.descFactorial j m) *
          (Nat.factorial (M - j - ell) * Nat.descFactorial (M - j) ell) := by
        grind
    ring
  have hchoose : (Nat.choose M j : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_pos hjM |>.ne'
  apply div_eq_div_iff hchoose (by
    exact_mod_cast Nat.descFactorial_pos.mpr hml |>.ne') |>.mpr
  have hcross' :
      (Nat.choose (M - m - ell) <| j - m : ℝ) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    exact_mod_cast hcross
  grind

private theorem prod_one_sub_lower {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := h₀ x <| Finset.mem_insert_self x s
    have hx₁ := h₁ x <| Finset.mem_insert_self x s
    have hs₀ := fun i hi => h₀ i <| Finset.mem_insert_of_mem hi
    have hs := Finset.sum_nonneg hs₀
    have hi := ih hs₀ fun i hi => h₁ i <| Finset.mem_insert_of_mem hi
    simp only [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith

/-- Half of M^k is a lower bound for the falling factorial when the total
excluded fraction is at most one half. -/
theorem descFactorial_half (M k : ℕ) (hk : 2 ≤ k) (hM : k * (k - 1) ≤ M) :
    (M : ℝ) ^ k / 2 ≤ (Nat.descFactorial M k : ℝ) := by
  have hkM := calc
    k = k * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left k <| by omega
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMne := ne_of_gt hMpos
  have hsum : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 =
      (k : ℝ) * (k - 1 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using (congrArg (fun n : ℕ => (n : ℝ)) <| Finset.sum_range_id_mul_two k)
  have hM' : (k : ℝ) * (k - 1 : ℕ) ≤ M := by exact_mod_cast hM
  have hsum_div : (∑ i ∈ Finset.range k, (i : ℝ) / M) ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    apply div_le_iff₀ hMpos |>.mpr
    nlinarith
  have hprod : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    have hp := prod_one_sub_lower (Finset.range k) (fun i => (i : ℝ) / M)
      (fun i _ => by positivity) fun i hi => div_le_one hMpos |>.mpr <| by
        exact_mod_cast (Nat.le_trans (Nat.le_of_lt <| Finset.mem_range.mp hi) hkM)
    linarith
  have hfall : (Nat.descFactorial M k : ℝ) =
      (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    calc
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) - i) := by
        simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        exact Nat.cast_sub <| Nat.le_trans (Nat.le_of_lt <| Finset.mem_range.mp hi) hkM
      _ = ∏ i ∈ Finset.range k, ((M : ℝ) * (1 - (i : ℝ) / M)) := by
        field_simp
    rw [Finset.prod_mul_distrib]; simp
  exact le_of_eq_of_le (by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hprod <| by positivity) hfall.symm

private theorem rpow_weight_pow (p w : ℝ) (hp : 0 ≤ p) (k j : ℕ)
    (he : w * (k : ℝ) = j) : (p ^ w) ^ k = p ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, he, Real.rpow_natCast]

/-- The elementary beta-function maximum needed for probe suppression,
obtained from weighted AM–GM. -/
theorem beta_power_bound (m ell : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ^ m * (1 - t) ^ ell ≤ (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  let S : ℝ := (m : ℝ) + ell
  let wm : ℝ := (m : ℝ) / S
  let we : ℝ := (ell : ℝ) / S
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hepos : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell by omega)
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hwmpos : 0 < wm := div_pos hmpos hSpos
  have hwepos : 0 < we := div_pos hepos hSpos
  have hw : wm + we = 1 := by
    dsimp [wm, we]
    rw [← add_div]
    exact div_self <| ne_of_gt hSpos
  have hp₁ : 0 ≤ t / wm := div_nonneg ht₀ hwmpos.le
  have hp₂ : 0 ≤ (1 - t) / we := div_nonneg (by linarith) hwepos.le
  have harith : wm * (t / wm) + we * ((1 - t) / we) = 1 := by
    field_simp [ne_of_gt hwmpos, ne_of_gt hwepos]
    ring
  have ham : (t / wm) ^ wm * ((1 - t) / we) ^ we ≤ 1 :=
    Real.geom_mean_le_arith_mean2_weighted hwmpos.le hwepos.le hp₁ hp₂ hw |>.trans_eq harith
  have hexpm : wm * ((m + ell : ℕ) : ℝ) = m := by
    simp only [Nat.cast_add]
    change (m : ℝ) / S * S = m
    exact div_mul_cancel₀ _ <| ne_of_gt hSpos
  have hexpe : we * ((m + ell : ℕ) : ℝ) = ell := by
    simp only [Nat.cast_add]
    change (ell : ℝ) / S * S = ell
    exact div_mul_cancel₀ _ <| ne_of_gt hSpos
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hp₁ wm) <| Real.rpow_nonneg hp₂ we) ham <| m + ell
  rw [mul_pow, rpow_weight_pow _ _ hp₁ _ _ hexpm,
    rpow_weight_pow _ _ hp₂ _ _ hexpe, one_pow] at hpow
  rw [div_pow t wm m, div_pow (1 - t) we ell, div_mul_div_comm] at hpow
  have hbeta : t ^ m * (1 - t) ^ ell ≤ wm ^ m * we ^ ell :=
    div_le_one (mul_pos (pow_pos hwmpos m) <| pow_pos hwepos ell) |>.mp hpow
  have hwm : wm ≤ 1 := div_le_one hSpos |>.mpr <| by dsimp [S]; linarith
  have hwe : we ≤ (ell : ℝ) / m :=
    div_le_div_of_nonneg_left hepos.le hmpos <| by dsimp [S]; linarith
  have hbound := mul_le_mul (pow_le_one₀ (n := m) hwmpos.le hwm)
    (pow_le_pow_left₀ hwepos.le hwe ell) (pow_nonneg hwepos.le ell) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul, div_pow] using hbeta.trans hbound

/-- The suppression bound for a symmetric component containing all m probes
and excluding all ell averaged coordinates. -/
theorem hoeffding_fraction_bound (M m ell j : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hM : (m + ell) * (m + ell - 1) ≤ M) (hj : j ≤ M) :
    (Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell /
      Nat.descFactorial M (m + ell) ≤ 2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  have hk : 2 ≤ m + ell := by omega
  have hkM := calc
    m + ell = (m + ell) * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ <| by omega
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hdpos : 0 < (Nat.descFactorial M <| m + ell : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hkM
  let c := (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb := beta_power_bound m ell hm he ((j : ℝ) / M)
    (by positivity) <| div_le_one hMpos |>.mpr <| by exact_mod_cast hj
  have hscale : ((j : ℝ) / M) ^ m * (1 - (j : ℝ) / M) ^ ell =
      (j : ℝ) ^ m * (M - j : ℕ) ^ ell / (M : ℝ) ^ (m + ell) := by
    rw [Nat.cast_sub hj, pow_add]
    rw [show 1 - (j : ℝ) / M = ((M : ℝ) - j) / M by
      field_simp, div_pow, div_pow, div_mul_div_comm]
  rw [hscale] at hb
  have hnpow :=
    div_le_iff₀ (pow_pos hMpos <| m + ell) |>.mp hb
  have hjpow : (Nat.descFactorial j m : ℝ) ≤ (j : ℝ) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow j m
  have hepow : (Nat.descFactorial (M - j) ell : ℝ) ≤ (M - j : ℕ) ^ ell := by
    exact_mod_cast Nat.descFactorial_le_pow (M - j) ell
  have hn := mul_le_mul hjpow hepow (by positivity) (by positivity) |>.trans hnpow
  have hd := mul_le_mul_of_nonneg_left (descFactorial_half M (m + ell) hk hM) hc
  apply div_le_iff₀ hdpos |>.mpr
  grind

open scoped Classical

theorem norm_weighted_sum_sq {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) :
    ‖∑ x, (w x : ℂ) * f x‖ ^ 2 ≤ (∑ x, w x) * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hn : ‖∑ x, (w x : ℂ) * f x‖ ≤ ∑ x, w x * ‖f x‖ := le_of_le_of_eq (norm_sum_le _ _) <| by
        apply Finset.sum_congr rfl
        intro x _
        simp [abs_of_nonneg <| hw x]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2 |>.trans <| Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) <| sq_nonneg _)
    fun x _ => le_of_eq <| by ring

theorem finite_collapse_l2 {α β : Type*} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (f : α → ℂ)
    (s : Finset β) (R : ℝ) (hR : 0 ≤ R)
    (hρ : ∀ n ∈ s, (∑ x, if P x = n then w x else 0) ≤ R) :
    (∑ n ∈ s, ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2) ≤
      R * (∑ x, w x * ‖f x‖ ^ 2) := by
  have hcs (n : β) :
      ‖∑ x, if P x = n then (w x : ℂ) * f x else 0‖ ^ 2 ≤
        (∑ x, if P x = n then w x else 0) *
          (∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) := by
    simpa [apply_ite, ite_mul] using (norm_weighted_sum_sq (fun x => if P x = n then w x else 0)
      (fun x => by split_ifs <;> first | exact hw x | exact le_rfl) f)
  have henergy :
      (∑ n ∈ s, ∑ x, if P x = n then w x * ‖f x‖ ^ 2 else 0) ≤
        ∑ x, w x * ‖f x‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    have hwf : 0 ≤ w x * ‖f x‖ ^ 2 := mul_nonneg (hw x) <| sq_nonneg _
    by_cases hx : P x ∈ s
    · simp [hx]
    · simp [hx, hwf]
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      exact hcs n |>.trans (mul_le_mul_of_nonneg_right (hρ n hn)
        (Finset.sum_nonneg (fun x _ => by
          split_ifs
          · bound
          · exact le_rfl)))
    _ ≤ _ := le_of_eq_of_le (Finset.mul_sum ..).symm <| mul_le_mul_of_nonneg_left henergy hR

section
variable (G : Core.PrimeGroups)

theorem mass_nonneg (g : Fin G.size) : 0 ≤ Core.mass G g := Finset.sum_nonneg fun _ _ => by positivity

theorem mu_nonneg (g : Fin G.size) (p : ℕ) : 0 ≤ Core.mu G g p := by
  have h := mass_nonneg G g
  unfold Core.mu
  positivity

theorem tupleWeight_nonneg (k : Fin G.size → ℕ) (z : Core.Tuple G k) :
    0 ≤ Core.tupleWeight G k z := Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun j _ => mu_nonneg G g (z g j).val

end
open OAI.LargePrimeGaps

theorem e_eq_bvExp (t : ℝ) : Core.e t = bvExp t := by
  unfold Core.e bvExp
  congr 1
  push_cast
  ring

private theorem interval_from_real_bounds (s : Finset ℤ) (X H : ℝ)
    (hs : ∀ n ∈ s, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H) :
    ∀ n ∈ s, ⌈X⌉ ≤ n ∧ n < ⌈X⌉ + (⌊H⌋₊ + 1 : ℕ) := by
  intro n hn
  have hlo := Int.ceil_le.mpr (hs n hn).1
  have hceil := Int.le_ceil X
  have hoff : ((n - ⌈X⌉).toNat : ℝ) = (n : ℝ) - ⌈X⌉ := by
    exact_mod_cast (show ((n - ⌈X⌉).toNat : ℤ) = n - ⌈X⌉ by omega)
  have hnat : (n - ⌈X⌉).toNat ≤ ⌊H⌋₊ := Nat.le_floor <| by linarith [(hs n hn).2]
  exact ⟨hlo, by omega⟩

/-- §3 integer bilinear estimate, including intervals with arbitrary origins
and coefficients with arbitrary holes in their support. -/
theorem integer_bilinear (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U V N M α β : ℝ) (u : ℤ) (r : ℕ)
      (s t : Finset ℤ) (a b : ℤ → ℂ),
      1 ≤ U → 1 ≤ V → 1 ≤ r → Nat.Coprime u.natAbs r →
      α = (u : ℝ) / r + β → |β| ≤ (r : ℝ) ^ (-2 : ℤ) →
      (∀ n ∈ s, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + C * U) →
      (∀ v ∈ t, M ≤ (v : ℝ) ∧ (v : ℝ) ≤ M + C * V) →
      ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ≤
        K * Real.sqrt (∑ n ∈ s, ‖a n‖ ^ 2) * Real.sqrt (∑ v ∈ t, ‖b v‖ ^ 2) *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let B := max (C + 1) <| 2 * (1 + (Real.log 2)⁻¹)
  let K₂ := (2 * C + 1) * B
  have hB₁ : C + 1 ≤ B := le_max_left _ _
  have hB₂ : 2 * (1 + (Real.log 2)⁻¹) ≤ B := le_max_right _ _
  have hKpos : 0 < K₂ := mul_pos (by linarith) <| lt_of_lt_of_le (by linarith) hB₁
  refine ⟨Real.sqrt K₂, Real.sqrt_pos.mpr hKpos, ?_⟩
  intro U V N M α β u r s t a b hU hV hr hu hα hβ hs ht
  have hUpos : 0 < U := by linarith
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ' : |β| ≤ 1 / (r : ℝ) ^ 2 := by
    simpa only [zpow_neg, zpow_ofNat, one_div] using hβ
  have hti : ∀ v ∈ t, ⌈M⌉ ≤ v ∧ (v : ℝ) - ⌈M⌉ ≤ C * V := fun v hv => ⟨Int.ceil_le.mpr (ht v hv).1, by linarith [(ht v hv).2, Int.le_ceil M]⟩
  have hsi := interval_from_real_bounds s N (C * U) hs
  let Ea := ∑ n ∈ s, ‖a n‖ ^ 2
  let Eb := ∑ v ∈ t, ‖b v‖ ^ 2
  let F := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hEa : 0 ≤ Ea := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEb : 0 ≤ Eb := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlog₂ : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hlog : Real.log 2 ≤ Real.log (2 * (r : ℝ)) :=
    Real.log_le_log (by norm_num) <| by linarith
  have hlogpos := hlog₂.trans_le hlog
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hcount : 2 * (C * V) / r + 1 ≤ (2 * C + 1) * (1 + V / r) := by
    have hvr : 0 ≤ V / (r : ℝ) := by positivity
    rw [show 2 * (C * V) / (r : ℝ) = 2 * C * (V / r) by ring]
    nlinarith
  have hlen : ((⌊C * U⌋₊ + 1 : ℕ) : ℝ) ≤ B * U := by
    have hf := Nat.floor_le <| show 0 ≤ C * U by positivity
    have hcu : (C + 1) * U ≤ B * U := mul_le_mul_of_nonneg_right hB₁ hUpos.le
    push_cast
    linarith
  have hH : (harmonic <| 2 * r : ℝ) ≤ 1 + Real.log (2 * (r : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using harmonic_le_one_add_log <| 2 * r
  have hlogcost : 1 + Real.log (2 * (r : ℝ)) ≤
      (1 + (Real.log 2)⁻¹) * Real.log (2 * (r : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hlog <| inv_nonneg.mpr hlog₂.le
    rw [inv_mul_cancel₀ <| ne_of_gt hlog₂] at hh
    nlinarith
  have hHbound : 2 * (r : ℝ) * (harmonic <| 2 * r : ℝ) ≤
      B * ((r : ℝ) * Real.log (2 * (r : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_left (hH.trans hlogcost) <| show 0 ≤ 2 * (r : ℝ) by positivity
    have hb := mul_le_mul_of_nonneg_right hB₂
      <| show 0 ≤ (r : ℝ) * Real.log (2 * (r : ℝ)) by positivity
    nlinarith
  have henergy : (∑ v ∈ t, ‖∑ n ∈ s, a n * bvExp (α * n * v)‖ ^ 2) ≤ K₂ * F * Ea := by
    calc
      _ ≤ (2 * (C * V) / r + 1) * (B * (U + r * Real.log (2 * r))) * Ea :=
        le_trans (rational_block_large_sieve α β u r hr hu hα hβ' t ⌈M⌉ (C * V)
            (by positivity) hti s ⌈N⌉ (⌊C * U⌋₊ + 1) a hsi) <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by
            nlinarith [hlen, hHbound]) <| by positivity) hEa
      _ ≤ (2 * C + 1) * (1 + V / r) * (B * (U + r * Real.log (2 * r))) * Ea := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcount <| by positivity) hEa
      _ = K₂ * ((1 + V / r) * (U + r * Real.log (2 * r))) * Ea := by ring
      _ ≤ _ := by
        bound
  have heq : (∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)) =
      ∑ v ∈ t, b v * (∑ n ∈ s, a n * bvExp (α * n * v)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [e_eq_bvExp]
    ring
  have hsq : ‖∑ n ∈ s, ∑ v ∈ t, a n * b v * Core.e (α * n * v)‖ ^ 2 ≤ K₂ * Ea * Eb * F := by
    rw [heq]
    have hc := norm_sum_mul_sq t b fun v => ∑ n ∈ s, a n * bvExp (α * n * v)
    have hh := hc.trans <| mul_le_mul_of_nonneg_left henergy hEb
    convert hh using 1; dsimp [Eb]; ring
  have hrhs : 0 ≤ Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F := by positivity
  have hrhssq : (Real.sqrt K₂ * Real.sqrt Ea * Real.sqrt Eb * Real.sqrt F) ^ 2 = K₂ * Ea * Eb * F := by
    simp only [mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hEa, Real.sq_sqrt hEb, Real.sq_sqrt hF]
  apply sq_le_sq₀ (norm_nonneg _) hrhs |>.mp
  simpa only [hrhssq] using hsq

end Erdos821.S34.Proofs
