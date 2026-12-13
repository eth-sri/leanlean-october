module

public import ThreeSumApsp.Spec.Sec3.Theorem17.Parameters
public import ImprovedExponents.Pipeline.HostBound

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Filter

theorem eventually_le_rpow {d : ℝ} (hd0 : 0 < d) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) ^ d :=
  ((tendsto_rpow_atTop hd0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

structure HostParams (d η : ℝ) (n Dn gn : ℕ) : Prop where
  one_le_n : 1 ≤ n
  sixteen_le : 16 ≤ Dn
  le_n : Dn ≤ n
  one_le_g : 1 ≤ gn
  g_le_sqrt : (gn : ℝ) ≤ Real.sqrt Dn
  D_le : (Dn : ℝ) ≤ (n : ℝ) ^ d
  le_D : (n : ℝ) ^ d / 2 ≤ Dn
  rpow_le_g : (Dn : ℝ) ^ η ≤ gn
  g_le_rpow : (gn : ℝ) ≤ 2 * (Dn : ℝ) ^ η

theorem eventually_hostParams {d η : ℝ} {D g : ℕ → ℕ} (hd0 : 0 < d) (hd1 : d ≤ 1) (hη0 : 0 < η)
    (hη1 : η < 1 / 2) (hD : ∀ n, D n = ⌊(n : ℝ) ^ d⌋₊) (hg : ∀ n, g n = ⌈(D n : ℝ) ^ η⌉₊) :
    ∀ᶠ n : ℕ in atTop, HostParams d η n (D n) (g n) := by
  have hτ : 0 < 1 / 2 - η := by linarith
  filter_upwards [eventually_le_rpow hd0 (max 16 (2 * (2 : ℝ) ^ (1 / (1 / 2 - η)))),
    eventually_ge_atTop 1] with n hn hn1
  have h16 : (16 : ℝ) ≤ (n : ℝ) ^ d := (le_max_left _ _).trans hn
  have hB : 2 * (2 : ℝ) ^ (1 / (1 / 2 - η)) ≤ (n : ℝ) ^ d := (le_max_right _ _).trans hn
  have hfl : (D n : ℝ) ≤ (n : ℝ) ^ d := hD n ▸ Nat.floor_le (by positivity)
  have hlt : (n : ℝ) ^ d < (D n : ℝ) + 1 := hD n ▸ Nat.lt_floor_add_one _
  have hD16 : 16 ≤ D n := hD n ▸ Nat.le_floor (by exact_mod_cast h16)
  have hX16 : (16 : ℝ) ≤ D n := by exact_mod_cast hD16
  have hXη1 : 1 ≤ (D n : ℝ) ^ η := Real.one_le_rpow (by linarith) hη0.le
  have hgl : (D n : ℝ) ^ η ≤ g n := hg n ▸ Nat.le_ceil _
  have hgu : (g n : ℝ) < (D n : ℝ) ^ η + 1 := hg n ▸ Nat.ceil_lt_add_one (by positivity)
  have h2 : (2 : ℝ) ≤ (D n : ℝ) ^ (1 / 2 - η) := by
    have := Real.rpow_le_rpow (by positivity) (by linarith : (2 : ℝ) ^ (1 / (1 / 2 - η)) ≤ D n) hτ.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hτ.ne', Real.rpow_one] at this
  have hsqrt : Real.sqrt (D n) = (D n : ℝ) ^ η * (D n : ℝ) ^ (1 / 2 - η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; congr 1; ring
  exact ⟨hn1, hD16,
    (Nat.cast_le (α := ℝ).1 <| hfl.trans <|
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hd1).trans_eq (Real.rpow_one _)),
    (Nat.one_le_cast (α := ℝ).1 <| hXη1.trans hgl),
    (by rw [hsqrt]; nlinarith), hfl, by linarith, hgl, by linarith⟩

namespace HostParams
variable {d η : ℝ} {n Dn gn : ℕ}

theorem g_le (h : HostParams d η n Dn gn) (hη0 : 0 ≤ η) : (gn : ℝ) ≤ 2 * (n : ℝ) ^ (d * η) := by
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) h.D_le hη0
  rw [← Real.rpow_mul (Nat.cast_nonneg _)] at h1; linarith [h.g_le_rpow]

theorem inv_g_le (h : HostParams d η n Dn gn) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    1 / (gn : ℝ) ≤ 2 * (n : ℝ) ^ (-(d * η)) := by
  have hN0 : (0 : ℝ) < n := by exact_mod_cast h.one_le_n
  have h1 := Real.rpow_le_rpow (by positivity) h.le_D hη0
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN0.le] at h1
  have h2 : (2 : ℝ) ^ η ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1).trans_eq (Real.rpow_one _)
  have h3 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) ^ (d * η)) (by positivity) h2
  rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv,
    div_le_div_iff₀ (by exact_mod_cast h.one_le_g) (by positivity)]
  linarith [h.rpow_le_g]

theorem inv_sqrt_le (h : HostParams d η n Dn gn) :
    1 / Real.sqrt Dn ≤ 2 * (n : ℝ) ^ (-(d / 2)) := by
  have hN0 : (0 : ℝ) < n := by exact_mod_cast h.one_le_n
  have hX0 : (0 : ℝ) < Dn := by exact_mod_cast (by norm_num : 0 < 16).trans_le h.sixteen_le
  have h1 : (n : ℝ) ^ (d / 2) ≤ 2 * Real.sqrt Dn := by
    rw [show (n : ℝ) ^ (d / 2) = Real.sqrt ((n : ℝ) ^ d) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring, Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hX0.le]; linarith [h.le_D]⟩
  rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.2 hX0) (by positivity)]
  linarith

theorem pieceSize_bounds (P : HostParams d η n Dn gn) :
    1 / 8 * (Dn : ℝ) ^ (1 - η) ≤ ((pieceSizeNat Dn gn * Nat.sqrt Dn : ℕ) : ℝ) ∧
      ((pieceSizeNat Dn gn * Nat.sqrt Dn : ℕ) : ℝ) ≤ 2 * (Dn : ℝ) ^ (1 - η) := by
  have hX0 : (0 : ℝ) < Dn := by exact_mod_cast (by norm_num : 0 < 16).trans_le P.sixteen_le
  have hg0 : (0 : ℝ) < gn := by exact_mod_cast P.one_le_g
  have hS1 : (Nat.sqrt Dn : ℝ) ≤ Real.sqrt Dn := Real.nat_sqrt_le_real_sqrt
  have hS2 : Real.sqrt Dn < (Nat.sqrt Dn : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hgS : (gn : ℝ) ≤ Nat.sqrt Dn := by
    exact_mod_cast (show gn ≤ Nat.sqrt Dn by
      rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]; exact Nat.le_floor P.g_le_sqrt)
  have hS0 : (0 : ℝ) ≤ Nat.sqrt Dn := Nat.cast_nonneg _
  have hpiece : pieceSizeNat Dn gn = ⌈(Nat.sqrt Dn : ℝ) / gn⌉₊ :=
    (Nat.ceil_div_eq_ceilDiv _ P.one_le_g).symm
  have hPl : (Nat.sqrt Dn : ℝ) / gn ≤ pieceSizeNat Dn gn := hpiece ▸ Nat.le_ceil _
  have hPu : (pieceSizeNat Dn gn : ℝ) < (Nat.sqrt Dn : ℝ) / gn + 1 :=
    hpiece ▸ Nat.ceil_lt_add_one (by positivity)
  have hq1 : 1 ≤ (Nat.sqrt Dn : ℝ) / gn := (one_le_div hg0).2 hgS
  have hSS : (Nat.sqrt Dn : ℝ) * Nat.sqrt Dn ≤ Dn :=
    (mul_le_mul hS1 hS1 hS0 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hX0.le)
  have hSS' : (Dn : ℝ) / 4 ≤ (Nat.sqrt Dn : ℝ) * Nat.sqrt Dn := by
    have hg1 : (1 : ℝ) ≤ gn := by exact_mod_cast P.one_le_g
    nlinarith [Real.mul_self_sqrt hX0.le]
  rw [Real.rpow_sub hX0, Real.rpow_one, Nat.cast_mul]
  refine ⟨?_, ?_⟩
  · have h1 := div_le_div₀ (mul_nonneg hS0 hS0) hSS' hg0 P.g_le_rpow
    have h2 := mul_le_mul_of_nonneg_right hPl hS0
    linarith [show 1 / 8 * ((Dn : ℝ) / (Dn : ℝ) ^ η) = (Dn : ℝ) / 4 / (2 * (Dn : ℝ) ^ η) by ring,
      show (Nat.sqrt Dn : ℝ) * Nat.sqrt Dn / gn = (Nat.sqrt Dn : ℝ) / gn * Nat.sqrt Dn by ring]
  · have h1 := mul_le_mul_of_nonneg_right (by linarith : (pieceSizeNat Dn gn : ℝ) ≤ 2 * ((Nat.sqrt Dn : ℝ) / gn)) hS0
    have h2 := div_le_div₀ hX0.le hSS (by positivity) P.rpow_le_g
    linarith [show 2 * ((Nat.sqrt Dn : ℝ) / gn) * Nat.sqrt Dn = 2 * ((Nat.sqrt Dn : ℝ) * Nat.sqrt Dn / gn) by ring]

end HostParams

structure CallParams (d a ε γ q K₁ K₂ : ℝ) (n Dcn : ℕ) : Prop where
  one_le : 1 ≤ Dcn
  le_rpow : (Dcn : ℝ) ≤ (n : ℝ) ^ ε
  le_n : (Dcn : ℝ) ≤ n
  neg_rpow_le : (Dcn : ℝ) ^ (-γ) ≤ K₁ * (n : ℝ) ^ (d * a * -γ)
  rpow_le : (Dcn : ℝ) ^ q ≤ K₂ * (n : ℝ) ^ (d * a * q)

theorem eventually_callParams {d η a ε γ q c₁ c₂ : ℝ} {D g Dc : ℕ → ℕ} (ha0 : 0 < a)
    (hda1 : d * a < 1) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hthin : d * a < ε) (hc₁ : 0 < c₁)
    (hP : ∀ᶠ n : ℕ in atTop, HostParams d η n (D n) (g n))
    (hDc : ∀ᶠ n : ℕ in atTop,
      c₁ * (D n : ℝ) ^ a ≤ (Dc n : ℝ) ∧ (Dc n : ℝ) ≤ c₂ * (D n : ℝ) ^ a) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ᶠ n : ℕ in atTop, CallParams d a ε γ q K₁ K₂ n (Dc n) := by
  have hτ : 0 < min ε 1 - d * a := sub_pos.2 (lt_min hthin hda1)
  have hc₀ : 0 < c₁ / (2 : ℝ) ^ a := by positivity
  refine ⟨(c₁ / (2 : ℝ) ^ a) ^ (-γ), (max c₂ 1) ^ q, by positivity, by positivity, ?_⟩
  filter_upwards [hP, hDc, eventually_le_rpow hτ (max c₂ 1)] with n P ⟨hYl, hYu⟩ hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast P.one_le_n
  have hN0 : (0 : ℝ) < n := by linarith
  have hXa : (D n : ℝ) ^ a ≤ (n : ℝ) ^ (d * a) := by
    rw [Real.rpow_mul hN0.le]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) P.D_le ha0.le
  have hXa' : (n : ℝ) ^ (d * a) / (2 : ℝ) ^ a ≤ (D n : ℝ) ^ a := by
    rw [Real.rpow_mul hN0.le, ← Real.div_rpow (by positivity) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) P.le_D ha0.le
  have hlow : c₁ / (2 : ℝ) ^ a * (n : ℝ) ^ (d * a) ≤ Dc n := by
    linarith [mul_le_mul_of_nonneg_left hXa' hc₁.le,
      show c₁ / (2 : ℝ) ^ a * (n : ℝ) ^ (d * a) = c₁ * ((n : ℝ) ^ (d * a) / (2 : ℝ) ^ a) by ring]
  have hup : (Dc n : ℝ) ≤ max c₂ 1 * (n : ℝ) ^ (d * a) :=
    hYu.trans (mul_le_mul (le_max_left _ _) hXa (by positivity) (by positivity))
  have hup' : max c₂ 1 * (n : ℝ) ^ (d * a) ≤ (n : ℝ) ^ min ε 1 := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hlow0 : 0 < c₁ / (2 : ℝ) ^ a * (n : ℝ) ^ (d * a) := by positivity
  have hY0 : (0 : ℝ) < Dc n := hlow0.trans_le hlow
  refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hY0),
    (hup.trans hup').trans (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)),
    (hup.trans hup').trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)).trans_eq (Real.rpow_one _)), ?_, ?_⟩
  · exact (Real.rpow_le_rpow_of_nonpos hlow0 hlow (by linarith)).trans_eq
      (by rw [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul hN0.le])
  · exact (Real.rpow_le_rpow hY0.le hup hq).trans_eq
      (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le])

end ImprovedExponents
