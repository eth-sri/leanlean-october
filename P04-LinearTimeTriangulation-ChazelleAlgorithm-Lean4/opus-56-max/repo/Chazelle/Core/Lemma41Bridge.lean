module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Main
public import Chazelle.Core.Lemma41Cover2
public import Chazelle.Core.Lemma41Levels

/-!
# WP-J, part 28: the cost of Lemma 4.1

With the oracle costs of `ShootCutSpec` (`F, G, H` at the final granularity `Gλ = γ'_λ`),
`l41Big ≤ K (lemma41Nat λ + 1)` for a constant `K` (`l41Big_le`).  Everything is measured in
`E = 2^(λ/75)`:
* `Gλ ≤ 2402 E^15`, `⌈log₂ Gλ⌉ + 1 ≤ 3λ`, `H(Gλ) ≤ 19216 E^3`, `F(Gλ) ≤ 14704 κ λ E^11`,
  `G(Gλ) ≤ 3κλ`, so one merge costs `≤ K₁ λ² E^14` per chord;
* the chords of a level: the leaves `≤ 10800 E^60` (two pieces per grade and Lemma 2.3), the
  merged nodes `≤ 252240 E^60`, so a level costs `≤ K₂ λ² E^74 = K₂ λ² 2^(74λ/75)`;
* with at most `⌈log₂ λ⌉ + 1` levels, the total is `O(lemma41Nat λ)`.
-/

namespace Chazelle.Core.L41

open Chazelle.Cost Finset

@[expose] public section

variable {x y L a J : ℕ}

/-- The oracle costs of `ShootCutSpec` with constant `κ`. -/
noncomputable def scF (κ : ℕ) (γ : ℕ) : ℕ :=
  κ * (Nat.clog 2 γ + 1) * rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) + κ

/-- The cutter's piece count of `ShootCutSpec`. -/
def scG (κ : ℕ) (γ : ℕ) : ℕ := κ * (Nat.clog 2 γ + 1)

attribute [grind =] scF scG

theorem cutGran_mono : Monotone cutGran := fun _ _ h =>
  gradeGran_mono (Nat.clog_mono_right 2 h)

theorem rpowCeil_mono (a : ℝ) (ha : 0 ≤ a) (h : x ≤ y) : rpowCeil x a ≤ rpowCeil y a :=
  Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) ha)

theorem scF_mono (κ : ℕ) : Monotone (scF κ) := by
  intro x y h
  unfold scF
  have h2 : cutGran x * (x + 1) ^ 2 ≤ cutGran y * (y + 1) ^ 2 :=
    Nat.mul_le_mul (cutGran_mono h) (auto Nat.pow_le_pow_left _ 2)
  have h3 := auto rpowCeil_mono (1 / 3)
  gcongr

theorem scG_mono (κ : ℕ) : Monotone (scG κ) := fun x y h => by
  unfold scG; gcongr

/-! ## Powers of `E = 2^(λ/75)` -/

/-- `E^k = 2^(kλ/75)`. -/
theorem E_pow (lam k : ℕ) : (2 ^ ((lam : ℝ) / 75)) ^ k = (2 : ℝ) ^ ((k : ℝ) * lam / 75) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; grind

theorem two_pow_le_E {n lam k : ℕ} {b : ℝ} (h : n ≤ k * lam / 75 + b) :
    2 ^ n ≤ 2 ^ b * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ k := by
  rw [E_pow, ← Real.rpow_natCast, two_rpow_mul_two_rpow]
  apply two_rpow_le_two_rpow; linarith

theorem ceilBeta_le_real (g : ℕ) : (ceilBeta g) ≤ (g : ℝ) / 5 + 1 := by
  have := Nat.ceil_lt_add_one (show 0 ≤ beta * g by rw [beta_eq]; positivity)
  unfold ceilBeta; rw [beta_eq] at this ⊢; linarith

theorem le_ceilBeta_real (g : ℕ) : g / 5 ≤ (ceilBeta g : ℝ) := by
  have := beta_mul_le_ceilBeta g; rw [beta_eq] at this; linarith

set_option hygiene false

local macro "set_E_2" : tactic => `(tactic| (
    set E := (2 : ℝ) ^ ((lam : ℝ) / 75) with hE))

local macro "have_hE74" : tactic => `(tactic| (
    have hE74 : 1 ≤ E ^ 74 := one_le_pow₀ (one_le_E lam)
    have hsq : lam ≤ (lam : ℝ) ^ 2 := by nlinarith))

section bounds

variable {lam : ℕ}

/-- `2^⌈βλ⌉ ≤ 2 E^15`. -/
theorem two_pow_ceilBeta_le (lam : ℕ) :
    2 ^ ceilBeta lam ≤ 2 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 15 := by
  simpa using two_pow_le_E (b := 1)
      (by have := ceilBeta_le_real lam; push_cast; linarith)

/-- `γ'_λ ≤ 2402 E^15`. -/
theorem gradeGran_le_E (lam : ℕ) :
    (gradeGran lam) ≤ 2402 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 15 := by
  have h1 := gradeGran_le_real lam
  grind [two_pow_ceilBeta_le]

/-- `⌈log₂ γ'_λ⌉ + 1 ≤ 3λ` for `λ ≥ 6`. -/
theorem clog_gradeGran_add_one_le (h6 : 6 ≤ lam) : Nat.clog 2 (gradeGran lam) + 1 ≤ 3 * lam := by
  have h1 := clog_gradeGran_le lam
  have h2 : Nat.clog 2 (gradeGran lam) ≤ Nat.clog 2 (gradeGran lam + 1) :=
    auto Nat.clog_mono_right 2
  have h3 := ceilBeta_le lam
  omega

/-- `H(γ'_λ) = γ'_{⌈log₂ γ'_λ⌉} ≤ 19216 E^3`. -/
theorem cutGran_le_E (lam : ℕ) :
    (cutGran (gradeGran lam)) ≤ 19216 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 3 := by
  unfold cutGran
  set CL := Nat.clog 2 (gradeGran lam) with hCL
  have h1 := gradeGran_le_real CL
  have hcl : CL ≤ (lam : ℝ) / 5 + 12 := by
    have a3 := ceilBeta_le_real lam
    have : CL ≤ (ceilBeta lam : ℝ) + 11 := by exact_mod_cast (le_trans (auto Nat.clog_mono_right 2) (clog_gradeGran_le lam))
    linarith
  have h2 : 2 ^ ceilBeta CL ≤ 2 ^ (4 : ℝ) * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 3 :=
    two_pow_le_E (by grind [ceilBeta_le_real])
  nlinarith

/-- `λ ≤ 150 E`. -/
theorem lam_le_E (lam : ℕ) : lam ≤ 150 * (2 : ℝ) ^ ((lam : ℝ) / 75) := by
  have := auto nat_le_two_rpow 75 _ lam
  grind

theorem one_le_E (lam : ℕ) : 1 ≤ (2 : ℝ) ^ ((lam : ℝ) / 75) :=
  auto Real.one_le_rpow _ (by positivity)

/-- `⌈(H (Gλ + 1)²)^{1/3}⌉ ≤ 4901 E^11`. -/
theorem rpowCeil_le_E (lam : ℕ) :
    (rpowCeil (cutGran (gradeGran lam) * (gradeGran lam + 1) ^ 2) (1 / 3)) ≤
      4901 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 11 := by
  set_E_2
  have hH := cutGran_le_E lam
  have hG := gradeGran_le_E lam
  rw [← hE] at hH hG
  set X := cutGran (gradeGran lam) * (gradeGran lam + 1) ^ 2 with hX
  have hroot : X ^ ((1 : ℝ) / 3) ≤ 4900 * E ^ 11 := by
    calc X ^ (1 / 3) ≤ ((4900 * E ^ 11) ^ 3) ^ (1 / 3) :=
          auto Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        rw [hX]; push_cast
        calc (cutGran (gradeGran lam)) * ((gradeGran lam) + 1) ^ 2
            ≤ (19216 * E ^ 3) * (2403 * E ^ 15) ^ 2 := by
              apply mul_le_mul hH (pow_le_pow_left₀ (by positivity) (by
                  have : 1 ≤ E ^ 15 := one_le_pow₀ (one_le_E lam)
                  linarith) 2) (by positivity) (by positivity)
          _ ≤ (4900 * E ^ 11) ^ 3 := by
              have : 0 ≤ E ^ 33 := by positivity
              grind)
      _ = 4900 * E ^ 11 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  unfold rpowCeil
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 3))
  have : 1 ≤ E ^ 11 := one_le_pow₀ (one_le_E lam)
  linarith

/-- **The cost factor of one merge**: `φ ≤ K₁ λ² E^14`. -/
theorem phiL_le (κM κ : ℕ) (h7 : 7 ≤ lam) (hL : L ≤ 2 ^ lam) :
    (phiL (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran lam) L) ≤
      (κM * κ ^ 2 * 14704 * 3 * 19368) * lam ^ 2 *
        ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 14 := by
  set_E_2
  have hE1 : 1 ≤ E := one_le_E lam
  have hl : lam ≤ 150 * E := lam_le_E lam
  have hl7 : (7 : ℝ) ≤ lam := by exact_mod_cast h7
  have hCL : ((Nat.clog 2 (gradeGran lam) + 1 : ℕ) : ℝ) ≤ 3 * lam := by
    exact_mod_cast auto clog_gradeGran_add_one_le
  have hR := rpowCeil_le_E lam
  have hH := cutGran_le_E lam
  rw [← hE] at hR hH
  have hLcR : (Nat.clog 2 (L + 1) : ℝ) ≤ lam + 1 := by exact_mod_cast (by
                                                           apply Nat.clog_le_of_le_pow
                                                           grind)
  unfold phiL scF scG
  push_cast
  push_cast at hCL
  set c := (Nat.clog 2 (gradeGran lam) : ℝ) + 1 with hc
  set r := (rpowCeil (cutGran (gradeGran lam) * (gradeGran lam + 1) ^ 2) ((1 : ℝ) / 3) : ℝ)
    with hr
  have hE11 : 1 ≤ E ^ 11 := one_le_pow₀ hE1
  have hEE : E ≤ E ^ 3 := by
    calc E = E ^ 1 := by grind
      _ ≤ E ^ 3 := auto pow_le_pow_right₀
  -- the three factors
  have hFb : κ * c * r + κ ≤ κ * 14704 * lam * E ^ 11 := by
    have : c * r ≤ 3 * lam * (4901 * E ^ 11) :=
      mul_le_mul hCL hR (by positivity) (by positivity)
    have h1 : 1 ≤ lam * E ^ 11 := by nlinarith
    nlinarith
  have hGb : κ * c ≤ κ * (3 * lam) := mul_le_mul_of_nonneg_left hCL (Nat.cast_nonneg _)
  have hHb : (cutGran (gradeGran lam)) + (Nat.clog 2 (L + 1)) + 1 ≤ 19368 * E ^ 3 := by
    grind
  calc κM * (κ * c * r + κ) * (κ * c) *
        ((cutGran (gradeGran lam)) + (Nat.clog 2 (L + 1)) + 1)
      ≤ κM * (κ * 14704 * lam * E ^ 11) * (κ * (3 * lam)) * (19368 * E ^ 3) := by
        gcongr
    _ = (κM * κ ^ 2 * 14704 * 3 * 19368) * lam ^ 2 * E ^ 14 := by ring

end bounds


section rest

variable {lam : ℕ}

/-- The chord bound of a leaf of grade `g`. -/
noncomputable def leafW (g : ℕ) : ℕ := 60 * (2 * 2 ^ g + 7) / gradeGran g

attribute [grind =] leafW

theorem leafW_le (g : ℕ) : leafW g ≤ 540 * 2 ^ (g - ceilBeta g) := by
  unfold leafW
  have hcb := ceilBeta_le g
  calc 60 * (2 * 2 ^ g + 7) / gradeGran g ≤ 540 * 2 ^ g / 2 ^ ceilBeta g :=
        auto Nat.div_le_div _ (two_pow_ceilBeta_le_gradeGran g) (by positivity)
    _ = 540 * 2 ^ (g - ceilBeta g) := by
        rw [show 2 ^ g = 2 ^ ceilBeta g * 2 ^ (g - ceilBeta g) by
            rw [← pow_add]; grind, show 540 * (2 ^ ceilBeta g * 2 ^ (g - ceilBeta g)) =
          2 ^ ceilBeta g * (540 * 2 ^ (g - ceilBeta g)) by ring,
          Nat.mul_div_cancel_left _ (by positivity)]

section
variable (h1 : 1 ≤ lam) (hL : L ≤ 2 ^ lam)
include h1 hL

/-- **The chords of the leaves**: `≤ 10800 E^60`. -/
theorem leafKb_le :
    (leafKb lam a L) ≤ 10800 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 60 := by
  have hsub : leafKb lam a L ≤ ((leafShp lam (a + L) a).map kb).sum :=
    sublist_sum_le ((List.filter_sublist).map kb)
  have hw := auto cover_weight_le (b := a + L) (x := a) leafW
  rw [← show (leafShp lam (a + L) a).map kb = (cover lam (a + L) a).map fun q => leafW q.1 by
      unfold leafShp; rw [List.map_map]; rfl] at hw
  have hsum : ∑ g ∈ range lam, leafW g ≤ ∑ g ∈ range lam, 540 * 2 ^ (g - ceilBeta g) :=
    Finset.sum_le_sum fun g _ => leafW_le g
  have hR : ((∑ g ∈ range lam, 540 * 2 ^ (g - ceilBeta g) : ℕ) : ℝ) ≤
      5400 * (2 ^ ((lam : ℝ) / 75)) ^ 60 := by
    push_cast
    rw [← Finset.mul_sum]
    have := resetCost_le lam
    have e : 2 ^ ((1 - beta) * lam) = ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 60 := by
      rw [E_pow, beta_eq]; grind
    grind
  have : (leafKb lam a L) ≤ 2 * ((∑ g ∈ range lam, 540 * 2 ^ (g - ceilBeta g) : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

/-- **The chords of the merged nodes**: `(120 L + 420 J) / (γ'_{λ-1} + 1) ≤ 252240 E^60`. -/
theorem mergedKb_le (hJ : J ≤ 2 * lam) :
    (((120 * L + 420 * J) / (gradeGran (lam - 1) + 1) : ℕ)) ≤
      252240 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 60 := by
  set_E_2
  have hl : lam ≤ 150 * E := lam_le_E lam
  refine le_trans (Nat.cast_div_le) ?_
  have hG0 : E ^ 15 ≤ 2 * ((gradeGran (lam - 1)) + 1) := by
    have a1 : ((2 ^ ceilBeta (lam - 1) : ℕ) : ℝ) ≤ gradeGran (lam - 1) := by
      exact_mod_cast (by grind)
    have a2 : E ^ 15 ≤ 2 ^ (1 : ℝ) * 2 ^ ((ceilBeta (lam - 1) : ℕ) : ℝ) := by
      rw [hE, E_pow, two_rpow_mul_two_rpow]
      apply two_rpow_le_two_rpow
      have := le_ceilBeta_real (lam - 1)
      have e : ((lam - 1 : ℕ)) = (lam : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
      grind
    rw [Real.rpow_natCast, Real.rpow_one] at a2
    grind
  push_cast
  rw [div_le_iff₀ (show 0 < (gradeGran (lam - 1) : ℝ) + 1 by positivity)]
  have hLR : L ≤ E ^ 75 := by
    have : ((L : ℕ)) ≤ ((2 ^ lam : ℕ) : ℝ) := by exact_mod_cast hL
    rw [hE, E_pow]; push_cast at this ⊢
    rw [show 75 * lam / 75 = (lam : ℝ) by ring, Real.rpow_natCast]; omega
  have hJR : J ≤ 300 * E := by
    have : (J : ℝ) ≤ 2 * lam := by exact_mod_cast hJ
    linarith
  have hE60 : 0 ≤ E ^ 60 := by positivity
  have hEE : E ≤ E ^ 75 := by
    calc E = E ^ 1 := by grind
      _ ≤ E ^ 75 := auto pow_le_pow_right₀ (one_le_E lam)
  nlinarith

end

/-- The constant of one level. -/
def lvK (κM κ : ℕ) : ℕ := κM * κ ^ 2 * 14704 * 3 * 19368 * 263340 + 728

attribute [grind =] lvK

section
variable (κM κ : ℕ) (h7 : 7 ≤ lam)
include h7

/-- **One level**: `lvBound ≤ K₂ λ² E^74`. -/
theorem lvBound_le (hL : L ≤ 2 ^ lam) (hJ : J ≤ 2 * lam) :
    (lvBound (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran lam) (gradeGran (lam - 1)) J L
      (leafKb lam a L)) ≤
      (lvK κM κ) * lam ^ 2 * ((2 : ℝ) ^ ((lam : ℝ) / 75)) ^ 74 := by
  unfold lvK
  set_E_2
  have hl : lam ≤ 150 * E := lam_le_E lam
  have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast (by omega)
  have hφ := phiL_le κM κ h7 hL
  have hLS := leafKb_le (a := a) (by omega) hL
  have hM := mergedKb_le (by omega) hL hJ
  rw [← hE] at hφ hLS hM
  have hJR : J ≤ 300 * E ^ 60 := by
    have : (J : ℝ) ≤ 2 * lam := by exact_mod_cast hJ
    have : E ≤ E ^ 60 := by
      calc E = E ^ 1 := by grind
        _ ≤ E ^ 60 := auto pow_le_pow_right₀ (one_le_E lam)
    linarith
  set R := (leafKb lam a L) + (((120 * L + 420 * J) / (gradeGran (lam - 1) + 1) : ℕ)) +
    (J : ℝ) with hR
  set K1 := (κM * κ ^ 2 * 14704 * 3 * 19368 : ℝ) with hK1
  have hK1 : 0 ≤ K1 := by positivity
  have hφ0 : (0 : ℝ) ≤ phiL (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran lam) L :=
    Nat.cast_nonneg _
  have hprod : (phiL (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran lam) L) * R ≤
      K1 * lam ^ 2 * E ^ 14 * (263340 * E ^ 60) :=
    mul_le_mul hφ (by linarith) (by positivity) (by positivity)
  have_hE74
  have hJ2 : (J : ℝ) ≤ 2 * lam := by exact_mod_cast hJ
  unfold lvBound
  push_cast
  rw [← hR] at *
  have hl2E : lam ^ 2 ≤ lam ^ 2 * E ^ 74 := by nlinarith
  grind

/-- **Lemma 4.1's step bound is `O(lemma41Nat λ)`.** -/
theorem l41Big_le (_hL1 : 2 ^ (lam - 1) < L)
    (hL : L ≤ 2 ^ lam) :
    l41Big (fun _ => κM) (scF κ) (scG κ) cutGran lam a L ≤
      (lvK κM κ + 400) * (lemma41Nat lam + 1) := by
  obtain ⟨K2, hK2⟩ : ∃ K2, lvK κM κ = K2 := by grind
  rw [hK2]
  set j := (cover lam (a + L) a).length with hj
  have hj2 : j ≤ 2 * lam := auto cover_length_le
  have hlv := auto lvBound_le κM κ (a := a)
  rw [hK2] at hlv
  set_E_2
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = lam ^ 2 * ((Nat.clog 2 lam) + 1) * E ^ 74 :=
    by grind
  have hN : V ≤ lemma41Nat lam := by
    unfold lemma41Nat
    rw [hV, show E ^ 74 = 2 ^ ((74 : ℝ) / 75 * lam) by
        grind [E_pow]]; exact Nat.le_ceil _
  have hl1 : (1 : ℝ) ≤ lam := by exact_mod_cast (by omega)
  have_hE74
  have hV1 : lam ^ 2 ≤ V := by
    calc lam ^ 2 = (lam : ℝ) ^ 2 * 1 := by ring
      _ ≤ lam ^ 2 * (((Nat.clog 2 lam) + 1) * E ^ 74) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = V := by grind
  have hV2 : ((Nat.clog 2 lam) + 1) ≤ V := by
    calc ((Nat.clog 2 lam) + 1) = ((Nat.clog 2 lam : ℝ) + 1) * 1 := by ring
      _ ≤ ((Nat.clog 2 lam) + 1) * (lam ^ 2 * E ^ 74) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = V := by grind
  have hjR : (j : ℝ) ≤ 2 * lam := by exact_mod_cast hj2
  have hmain : (Nat.clog 2 j) * ((lvBound (fun _ => κM) (scF κ) (scG κ) cutGran
      (gradeGran lam) (gradeGran (lam - 1)) j L (leafKb lam a L)) + 2) ≤
      K2 * V + 2 * V := by
    calc (Nat.clog 2 j) * ((lvBound (fun _ => κM) (scF κ) (scG κ) cutGran
          (gradeGran lam) (gradeGran (lam - 1)) j L (leafKb lam a L)) + 2)
        ≤ ((Nat.clog 2 lam) + 1) * (K2 * lam ^ 2 * E ^ 74 + 2) :=
          mul_le_mul (by exact_mod_cast (clog_le_of_le_two_mul hj2)) (by linarith) (by positivity) (by positivity)
      _ = K2 * V + 2 * ((Nat.clog 2 lam) + 1) := by grind
      _ ≤ K2 * V + 2 * V := by linarith
  have hbig : (l41Big (fun _ => κM) (scF κ) (scG κ) cutGran lam a L) ≤
      ((K2 + 400 : ℕ)) * V := by
    unfold l41Big
    grind
  have hfin : ((K2 + 400 : ℕ)) * V ≤ ((K2 + 400 : ℕ)) * ((lemma41Nat lam) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have : (l41Big (fun _ => κM) (scF κ) (scG κ) cutGran lam a L) ≤
      (((K2 + 400) * (lemma41Nat lam + 1) : ℕ) : ℝ) := by
    grind
  exact_mod_cast this
