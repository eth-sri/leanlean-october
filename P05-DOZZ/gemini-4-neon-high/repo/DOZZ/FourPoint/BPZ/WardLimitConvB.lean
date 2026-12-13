/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardLimitConvA

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_abs_mul_sub_mul_le {p p' u u' A B : ℝ} (hp : |p'| ≤ A) (hu : |u| ≤ B) :
    |p * u - p' * u'| ≤ |p - p'| * B + A * |u - u'| := by
  rw [show p * u - p' * u' = (p - p') * u + p' * (u - u') by ring]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)))

theorem bpz_frac_mul_le_one {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V) :
    S * V / ((S + 1) * (V + 1)) ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith

namespace BPZLimitData

theorem rho_abs_cutWeight_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {K : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y ≤ K ∧ kt y * normPlus y ^ (4 + γ ^ 2 * q) ≤ K)
    (hK0 : 0 ≤ K) (n : ℕ) (y : ℂ) :
    ρ y * |bpzWardCutWeight γ q n kt y| ≤ K ∧ ρ y * |k₂ y| ≤ K := by
  by_cases hy : ρ y = 0
  · simp [hy, hK0]
  have hw0 : 0 ≤ bpzWardCutWeight γ q n kt y := by
    unfold bpzWardCutWeight; have := hd.kt_nonneg y; have := Real.rpow_nonneg (bpz_normPlus_pos y).le (4 : ℝ); positivity
  obtain ⟨h1, h2⟩ := hK n (Nat.cast_nonneg n) y hy
  rw [← hd.k₂_eq] at h2; rw [abs_of_nonneg hw0, abs_of_nonneg (hd.k₂_nonneg y)]
  exact ⟨(mul_le_mul (hd.ρ_le_one y) h1 hw0 zero_le_one).trans (by linarith),
    (mul_le_mul (hd.ρ_le_one y) h2 (hd.k₂_nonneg y) zero_le_one).trans (by linarith)⟩

/-- The symmetric double integrals converge. -/
theorem conv_sym (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => ∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt)
        (fun w => bpzLamDeriv n w v) x y ∂bpzCutChaos P Xc γ n ω ∂bpzCutChaos P Xc γ n ω) atTop
      (fun ω => ∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂M ω ∂M ω) := by
  have : IsProbabilityMeasure P := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  have hatom := gmc_noAtoms_ae P X hp.hX γ hd.γ_pos hp.γ2 M hp.hM hp.hMm
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨R, hR0, hR⟩ := hd.rho_zero_of_norm
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  let Cs : ℝ := 2 * ‖v‖ * ((Lφ : ℝ) + B / δ)
  have hCs0 : 0 ≤ Cs := by positivity
  have hbd (n : ℕ) (x y : ℂ) : |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w => bpzLamDeriv n w v) x y| ≤ Cs * (K * K) :=
    (hd.abs_symKer_le hB hLφ zero_le_two v (fun w => abs_bpzLamDeriv_apply_le n w v) x y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 n x).1 (hd.rho_abs_cutWeight_le hK hK0 n y).1
        (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0) hCs0)
  have hbd₀ (x y : ℂ) : |bpzSymKer φ ρ k₂ (bpzKern v) x y| ≤ Cs * (K * K) :=
    (hd.abs_symKer_le hB hLφ zero_le_two v (fun w => (abs_bpzKern_le v w).trans
      (div_le_div_of_nonneg_right (by linarith [norm_nonneg v]) (norm_nonneg w))) x y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hd.rho_abs_cutWeight_le hK hK0 0 x).2 (hd.rho_abs_cutWeight_le hK hK0 0 y).2
        (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0) hCs0)
  have hzero : ∀ (k L : ℂ → ℝ) {x y : ℂ}, R < ‖x‖ ∨ R < ‖y‖ → bpzSymKer φ ρ k L x y = 0 := fun k L h => by
    unfold bpzSymKer; rcases h with h | h <;> [rw [hR _ h, hd.phi_zero_of_rho_zero (hR _ h)]; rw [hR _ h, hd.phi_zero_of_rho_zero (hR _ h)]] <;> ring
  refine hμ.tendstoInMeasure_double hatom
    (fun n => bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w => bpzLamDeriv n w v))
    (bpzSymKer φ ρ k₂ (bpzKern v))
    (fun n => measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas (hd.measurable_cutWeight n)
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n)))
    (measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas hd.k₂_meas (measurable_bpzKern v))
    hR0 hbd hbd₀ (fun _ _ _ h => hzero _ _ h) (fun _ _ h => hzero _ _ h) ?_ ?_
  · intro η hη ε hε
    let a : ℂ → ℝ := fun x => φ x * k₂ x; let b : ℂ → ℝ := fun x => ρ x * k₂ x
    have ha : Continuous a := by
      rw [show a = fun x => (φ x * kt x) * normPlus x ^ (4 + γ ^ 2 * q) from funext fun x => by dsimp [a]; rw [hd.k₂_eq]; ring]
      exact hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl (bpz_normPlus_pos x).ne')
    have hac : HasCompactSupport a := bpz_hasCompactSupport_of_ball (R := R) fun x hx => by dsimp [a]; rw [hd.phi_zero_of_rho_zero (hR x hx), zero_mul]
    have hbc : HasCompactSupport b := bpz_hasCompactSupport_of_ball (R := R) fun x hx => by dsimp [b]; rw [hR x hx, zero_mul]
    obtain ⟨Ba, hBa⟩ := ha.bounded_above_of_compact_support hac
    obtain ⟨Bb, hBb⟩ := hd.rho_k₂_cont.bounded_above_of_compact_support hbc
    let A := max Ba 0; let Bb' := max Bb 0; let V := ‖v‖
    have hA0 : 0 ≤ A := le_max_right _ _; have hB0' : 0 ≤ Bb' := le_max_right _ _; have hV0 : 0 ≤ V := norm_nonneg v
    have hAx (x : ℂ) : |a x| ≤ A := by rw [← Real.norm_eq_abs]; exact (hBa x).trans (le_max_left _ _)
    have hBx (x : ℂ) : |b x| ≤ Bb' := by rw [← Real.norm_eq_abs]; exact (hBb x).trans (le_max_left _ _)
    let e₀ := ε * η / ((A + Bb' + 1) * (V + 1))
    let δk := ε * (η / 2) ^ 2 / (6 * ((A * Bb' + 1) * (V + 1)))
    obtain ⟨δa, hδa, hua⟩ := bpz_unifCont_of_compact ha hac e₀ (by positivity)
    obtain ⟨δb, hδb, hub⟩ := bpz_unifCont_of_compact hd.rho_k₂_cont hbc e₀ (by positivity)
    refine ⟨min (min δa δb) (min (η / 2) δk), by positivity, fun x x' y hxy hxx' => ?_⟩
    have h1 : ‖x - x'‖ ≤ δa := hxx'.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ‖x - x'‖ ≤ δb := hxx'.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : ‖x - x'‖ ≤ η / 2 := hxx'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : ‖x - x'‖ ≤ δk := hxx'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx'y : η / 2 ≤ ‖x' - y‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub x x' y]
    have hPb : |(a x' * b y - a y * b x') / 2| ≤ A * Bb' := by
      rw [abs_div, abs_two]
      have := (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul (hAx x') (hBx y) (abs_nonneg _) hA0)
        (by rw [abs_mul]; exact mul_le_mul (hAx y) (hBx x') (abs_nonneg _) hA0)); linarith
    have hKb : |bpzKern v (x - y)| ≤ V / η := (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left hV0 hη hxy)
    have hPd : |(a x * b y - a y * b x) / 2 - (a x' * b y - a y * b x') / 2| ≤ e₀ * (A + Bb') / 2 := by
      rw [show (a x * b y - a y * b x) / 2 - (a x' * b y - a y * b x') / 2 = ((a x - a x') * b y - a y * (b x - b x')) / 2 by ring,
        abs_div, abs_two]
      have := (abs_sub _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul (hua x x' h1) (hBx y) (abs_nonneg _) (by positivity))
        (by rw [abs_mul]; exact mul_le_mul (hAx y) (hub x x' h2) (abs_nonneg _) hA0)); linarith
    have hKd : |bpzKern v (x - y) - bpzKern v (x' - y)| ≤ 3 * V * δk / (η / 2) ^ 2 := by
      have h := abs_bpzKern_sub_le v (half_pos hη) (by linarith) hx'y
      rw [show x - y - (x' - y) = x - x' by ring] at h; exact h.trans (by gcongr)
    have hfirst : e₀ * (A + Bb') / 2 * (V / η) ≤ ε / 2 := by
      rw [show e₀ * (A + Bb') / 2 * (V / η) = ε / 2 * ((A + Bb') * V / ((A + Bb' + 1) * (V + 1))) by dsimp [e₀]; field_simp]
      exact (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one (add_nonneg hA0 hB0') hV0) (by positivity)).trans_eq (mul_one _)
    have hsecond : A * Bb' * (3 * V * δk / (η / 2) ^ 2) ≤ ε / 2 := by
      rw [show A * Bb' * (3 * V * δk / (η / 2) ^ 2) = ε / 2 * (A * Bb' * V / ((A * Bb' + 1) * (V + 1))) by dsimp [δk]; field_simp; ring]
      exact (mul_le_mul_of_nonneg_left (bpz_frac_mul_le_one (mul_nonneg hA0 hB0') hV0) (by positivity)).trans_eq (mul_one _)
    have hsym (u w : ℂ) : bpzSymKer φ ρ k₂ (bpzKern v) u w = (a u * b w - a w * b u) / 2 * bpzKern v (u - w) := by
      unfold bpzSymKer; dsimp [a, b]; ring
    rw [hsym, hsym]
    exact (bpz_abs_mul_sub_mul_le hPb hKb).trans ((add_le_add (mul_le_mul_of_nonneg_right hPd (by positivity))
      (mul_le_mul_of_nonneg_left hKd (mul_nonneg hA0 hB0'))).trans (by linarith))
  · intro η hη ε hε
    let V := ‖v‖; have hV0 : 0 ≤ V := norm_nonneg v
    let ε' := ε * η / (2 * ((B + 1) * (K + 1) * (V + 1)))
    have htail : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-(n : ℝ)) < η := by
      simpa [Function.comp_def] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2).eventually
        (gt_mem_nhds (show (2 : ℝ) * 0 < η by linarith))
    filter_upwards [hd.cutWeight_tendsto ε' (by positivity), htail] with n hn htn x y hxy
    have hL : bpzLamDeriv n (x - y) v = bpzKern v (x - y) := bpzLamDeriv_apply_eq_kern n (lt_of_lt_of_le htn hxy) v
    rw [show bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w => bpzLamDeriv n w v) x y - bpzSymKer φ ρ k₂ (bpzKern v) x y =
        (φ x * ρ y - φ y * ρ x) * (bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y) * bpzKern v (x - y) / 2 by
      unfold bpzSymKer; beta_reduce; rw [hL]; ring]
    by_cases hρ0 : ρ x = 0 ∨ ρ y = 0
    · rcases hρ0 with h | h <;> (rw [h, hd.phi_zero_of_rho_zero h]; simp; positivity)
    push Not at hρ0; obtain ⟨hx0, hy0⟩ := hρ0
    have hdx := hd.k₂_eq ▸ hn x hx0; have hdy := hd.k₂_eq ▸ hn y hy0
    have hk1x := (hK n (Nat.cast_nonneg n) x hx0).1; have hk2y := hd.k₂_eq ▸ (hK n (Nat.cast_nonneg n) y hy0).2
    have hw0 : 0 ≤ bpzWardCutWeight γ q n kt x := by
      unfold bpzWardCutWeight; have := hd.kt_nonneg x; have := Real.rpow_nonneg (bpz_normPlus_pos x).le (4 : ℝ); positivity
    have hprod : |bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y| ≤ 2 * (K * ε') := by
      rw [show bpzWardCutWeight γ q n kt x * bpzWardCutWeight γ q n kt y - k₂ x * k₂ y =
          bpzWardCutWeight γ q n kt x * (bpzWardCutWeight γ q n kt y - k₂ y) + k₂ y * (bpzWardCutWeight γ q n kt x - k₂ x) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (hd.k₂_nonneg y)]
      linarith [mul_le_mul hk1x hdy (abs_nonneg _) hK0, mul_le_mul hk2y hdx (abs_nonneg _) hK0]
    have hφρ : |φ x * ρ y - φ y * ρ x| ≤ 2 * B := (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (hd.ρ_nonneg y), abs_of_nonneg (hd.ρ_nonneg x)]
      linarith [mul_le_mul (hB x) (hd.ρ_le_one y) (hd.ρ_nonneg y) hB0, mul_le_mul (hB y) (hd.ρ_le_one x) (hd.ρ_nonneg x) hB0])
    have hKb : |bpzKern v (x - y)| ≤ V / η := (abs_bpzKern_le v _).trans (div_le_div_of_nonneg_left hV0 hη hxy)
    rw [abs_div, abs_two, abs_mul, abs_mul]
    have h3 : B * K * V / ((B + 1) * (K + 1) * (V + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have h1 : B * K ≤ (B + 1) * (K + 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hV0, mul_nonneg (mul_nonneg hB0 hK0) hV0]
    calc _ ≤ 2 * B * (2 * (K * ε')) * (V / η) / 2 := by gcongr
      _ = ε * (B * K * V / ((B + 1) * (K + 1) * (V + 1))) := by dsimp [ε']; field_simp
      _ ≤ ε := (mul_le_mul_of_nonneg_left h3 hε.le).trans_eq (mul_one _)

end BPZLimitData

end DOZZ.Proofs
