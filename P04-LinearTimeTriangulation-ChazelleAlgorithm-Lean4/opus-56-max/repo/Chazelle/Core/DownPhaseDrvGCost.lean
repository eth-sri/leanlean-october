module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Bridge

/-!
# Down-phase driver, region procedure (D5), part 2: the cost of one merge

A merge of the region chain (merge grade `μ ≥ 7`, pieces of granularity `γ₀`,
`2 γ'_μ ≤ γ₀ ≤ 4096 · 2^⌈βμ⌉`, at most `128` merges before, union of `M ≤ 20 (2 · 2^μ + 1)`
edges) costs (the cost of `MergeSpec` with the oracles of `ShootCutSpec`)
`κM (x + y + 1) F(γ + 1) G(γ + 1) (H(γ + 1) + ⌈log₂ (M + 1)⌉ + 1)`, where the chord counts
`x, y` of the parts are bounded by Lemma 2.3 (`x (γ₀ + 1) ≤ 18480 (2M + 1)`).  This is
`O(lemma41Nat μ)` (`mcost_le`):

* `γ + 1 ≤ γ'_{μ+65}` and `M ≤ 2^(μ+65)`, so the oracle factors are at most `phiL` at grade
  `μ + 65`, `≤ K₁ (μ + 65)² E'^14` (`L41.phiL_le`), with `E' = 2^((μ+65)/75) ≤ 2 E`;
* the chords: `x + y + 1 ≤ 2236081 E^60` (`E = 2^(μ/75)`, `γ₀ + 1 ≥ 2 · 2^(μ/5)`).
-/

namespace Chazelle.Core.DrvG

open Chazelle.Cost L41

@[expose] public section

variable {μ γ₀ γ M x y : ℕ}

/-- The cost of one merge (the shape of `MergeSpec`'s cost with a constant `κ`). -/
def mcost (κM : ℕ) (F G H : ℕ → ℕ) (x y γ M : ℕ) : ℕ :=
  κM * (x + y + 1) * F (γ + fuseLoss) * G (γ + fuseLoss) *
    (H (γ + fuseLoss) + Nat.clog 2 (M + 1) + 1)

/-- The constant of `mcost_le`. -/
def mcK (κM κ : ℕ) : ℕ := κM * κ ^ 2 * 14704 * 3 * 19368 * 121 * 8192 * 2236081 + 1

attribute [grind =] mcK

theorem ceilBeta_add_65 (μ : ℕ) : ceilBeta μ + 13 ≤ ceilBeta (μ + 65) := by
  unfold ceilBeta
  rw [beta_eq, show (1 / 5 : ℝ) * ((μ + 65 : ℕ) : ℝ) = (1 / 5 : ℝ) * μ + (13 : ℕ) by grind, Nat.ceil_add_natCast (by positivity)]

/-- The granularity of the merges is served at grade `μ + 65`. -/
theorem gamma_le_gradeGran (hg1 : γ₀ ≤ 4096 * 2 ^ ceilBeta μ) (hγ : γ ≤ γ₀ + 128) :
    γ + fuseLoss ≤ gradeGran (μ + 65) := by
  have h1 : 2 ^ (ceilBeta μ + 13) ≤ 2 ^ ceilBeta (μ + 65) :=
    auto Nat.pow_le_pow_right _ (ceilBeta_add_65 μ)
  grind

theorem M_le_pow (hM : M ≤ 20 * (2 * 2 ^ μ + 1)) : M ≤ 2 ^ (μ + 65) := by
  grind

/-- The oracle factors of one merge are at most those of grade `μ + 65`. -/
theorem mcost_le_phiL (κM κ : ℕ) (hg1 : γ₀ ≤ 4096 * 2 ^ ceilBeta μ)
    (hγ : γ ≤ γ₀ + 128) :
    mcost κM (scF κ) (scG κ) cutGran x y γ M ≤
      (x + y + 1) * phiL (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran (μ + 65)) M := by
  have hg := gamma_le_gradeGran hg1 hγ
  have hF := scF_mono κ hg
  have hG := scG_mono κ hg
  have hH := cutGran_mono hg
  calc κM * (x + y + 1) * scF κ (γ + fuseLoss) * scG κ (γ + fuseLoss) *
        (cutGran (γ + fuseLoss) + Nat.clog 2 (M + 1) + 1)
      ≤ κM * (x + y + 1) * scF κ (gradeGran (μ + 65)) * scG κ (gradeGran (μ + 65)) *
        (cutGran (gradeGran (μ + 65)) + Nat.clog 2 (M + 1) + 1) := by gcongr
    _ = (x + y + 1) * (κM * scF κ (gradeGran (μ + 65)) * scG κ (gradeGran (μ + 65)) *
        (cutGran (gradeGran (μ + 65)) + Nat.clog 2 (M + 1) + 1)) := by ring

/-- `E^75 = 2^μ`. -/
theorem E_pow_75 (μ : ℕ) : (2 ^ ((μ : ℝ) / 75)) ^ 75 = (2 : ℝ) ^ μ := by
  rw [E_pow, ← Real.rpow_natCast]; grind

/-- **The cost of one merge of the region chain is `O(lemma41Nat μ)`.** -/
theorem mcost_le (κM κ : ℕ) (h7 : 7 ≤ μ) (hg0 : 2 * gradeGran μ ≤ γ₀)
    (hg1 : γ₀ ≤ 4096 * 2 ^ ceilBeta μ) (hγ : γ ≤ γ₀ + 128) (hM : M ≤ 20 * (2 * 2 ^ μ + 1))
    (hx : x * (γ₀ + 1) ≤ 18480 * (2 * M + 1)) (hy : y * (γ₀ + 1) ≤ 18480 * (2 * M + 1)) :
    mcost κM (scF κ) (scG κ) cutGran x y γ M ≤ mcK κM κ * lemma41Nat μ := by
  have hφ := auto phiL_le κM κ _ (M_le_pow hM)
  set E := (2 : ℝ) ^ ((μ : ℝ) / 75) with hE
  have hE' : ((2 : ℝ) ^ (((μ + 65 : ℕ) : ℝ) / 75)) ^ 14 ≤ 8192 * E ^ 14 := by
    rw [E_pow, hE, E_pow, show (2 : ℝ) ^ ((14 : ℕ) * ((μ + 65 : ℕ) : ℝ) / 75) =
        (2 : ℝ) ^ ((910 : ℝ) / 75) * (2 : ℝ) ^ ((14 : ℕ) * (μ : ℝ) / 75) by
        rw [← Real.rpow_add (by norm_num)]; grind]
    have h13 : 2 ^ ((910 : ℝ) / 75) ≤ (2 : ℝ) ^ (13 : ℝ) :=
      auto Real.rpow_le_rpow_of_exponent_le
    rw [show (2 : ℝ) ^ (13 : ℝ) = 8192 by norm_num] at h13
    have : 0 ≤ (2 : ℝ) ^ ((14 : ℕ) * (μ : ℝ) / 75) := by positivity
    nlinarith
  -- `(μ + 65)² ≤ 121 μ²`
  have hμ : (((μ + 65 : ℕ))) ^ 2 ≤ 121 * (μ : ℝ) ^ 2 := by
    have : (7 : ℝ) ≤ μ := by exact_mod_cast h7
    push_cast; nlinarith
  -- the chords
  have hgg : (2 : ℝ) ^ ceilBeta μ ≤ gradeGran μ := by
    exact_mod_cast (by grind)
  have hcb : 2 ^ ((μ : ℝ) / 5) ≤ (2 : ℝ) ^ ceilBeta μ := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := le_ceilBeta_real μ; linarith
  have hE15 : E ^ 15 = 2 ^ ((μ : ℝ) / 5) := by
    rw [hE, E_pow]; grind
  have hM2 : 2 * M + 1 ≤ 121 * E ^ 75 := by
    rw [E_pow_75]
    have : (M : ℝ) ≤ 20 * (2 * 2 ^ μ + 1) := by exact_mod_cast hM
    have : (1 : ℝ) ≤ 2 ^ μ := auto one_le_pow₀
    linarith
  have hxyR : ((x + y + 1 : ℕ)) * (γ₀ + 1) ≤ 36960 * (121 * E ^ 75) + (γ₀ + 1) := by
    have hx' : x * (γ₀ + 1) ≤ 18480 * (2 * (M : ℝ) + 1) := by exact_mod_cast hx
    have hy' : y * (γ₀ + 1) ≤ 18480 * (2 * (M : ℝ) + 1) := by exact_mod_cast hy
    grind
  have hxy : ((x + y + 1 : ℕ) : ℝ) ≤ 2236081 * E ^ 60 := by
    have hE60 : 1 ≤ E ^ 60 := one_le_pow₀ (one_le_E μ)
    have hb : ((x + y + 1 : ℕ) : ℝ) * ((γ₀ : ℝ) + 1) ≤
        (2236081 * E ^ 60) * ((γ₀ : ℝ) + 1) := by
      have a1 : 36960 * (121 * E ^ 75) ≤ 2236080 * E ^ 60 * (γ₀ + 1) := by
        rw [show E ^ 75 = E ^ 15 * E ^ 60 by grind]
        have : 2 * E ^ 15 * E ^ 60 ≤ (γ₀ + 1) * E ^ 60 :=
          mul_le_mul_of_nonneg_right (by
            have : (2 * gradeGran μ : ℝ) ≤ γ₀ := by exact_mod_cast hg0
            grind) (by positivity)
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_right hb (by positivity)
  -- lemma41Nat
  have hN : (μ : ℝ) ^ 2 * E ^ 74 ≤ lemma41Nat μ := by
    unfold lemma41Nat
    rw [show E ^ 74 = 2 ^ ((74 : ℝ) / 75 * μ) by
        rw [hE, E_pow]; grind]
    calc μ ^ 2 * 2 ^ ((74 : ℝ) / 75 * μ)
        ≤ μ ^ 2 * ((Nat.clog 2 μ) + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * μ) := by
          have : 0 ≤ μ ^ 2 * (2 : ℝ) ^ ((74 : ℝ) / 75 * μ) := by positivity
          nlinarith
      _ ≤ _ := Nat.le_ceil _
  -- assemble
  set K1 := (κM * κ ^ 2 * 14704 * 3 * 19368 : ℝ) with hK1
  exact_mod_cast (show (mcost κM (scF κ) (scG κ) cutGran x y γ M : ℝ) ≤
      ((mcK κM κ * lemma41Nat μ : ℕ) : ℝ) by
      push_cast
      calc _ ≤ (K1 * 121 * 8192 * 2236081) * ((μ : ℝ) ^ 2 * E ^ 74) := (by
          calc _ ≤ ((x + y + 1 : ℕ) : ℝ) *
                (phiL (fun _ => κM) (scF κ) (scG κ) cutGran (gradeGran (μ + 65)) M : ℝ) := (by exact_mod_cast (mcost_le_phiL κM κ hg1 hγ))
            _ ≤ (2236081 * E ^ 60) * (K1 * (121 * (μ : ℝ) ^ 2) * (8192 * E ^ 14)) :=
                mul_le_mul hxy (by
              calc _ ≤ K1 * (((μ + 65 : ℕ) : ℝ)) ^ 2 * ((2 : ℝ) ^ (((μ + 65 : ℕ) : ℝ) / 75)) ^ 14 := hφ
                _ ≤ K1 * (121 * (μ : ℝ) ^ 2) * (8192 * E ^ 14) := by gcongr) (Nat.cast_nonneg _) (by positivity)
            _ = (K1 * 121 * 8192 * 2236081) * ((μ : ℝ) ^ 2 * E ^ 74) := by ring)
        _ ≤ (mcK κM κ : ℝ) * (lemma41Nat μ : ℝ) := mul_le_mul (by
          unfold mcK; grind) hN (by positivity) (Nat.cast_nonneg _))
