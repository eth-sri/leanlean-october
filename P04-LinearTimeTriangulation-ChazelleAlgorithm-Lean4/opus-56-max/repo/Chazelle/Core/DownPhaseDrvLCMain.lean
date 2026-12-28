module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRCostSpec
public import Chazelle.Core.Lemma41Bridge

/-!
# Down-phase driver: the cost arithmetic of one level (D11), `DrvR.LvCostSpec`

**`lvCostSpec : DrvR.LvCostSpec`**.  Everything is measured in `E = 2^(μ/75)` (the tools of
`Lemma41Bridge`): `lemma41Nat μ ≥ μ² E^74` (`lemma41Nat_ge`), `lvNch μ ≤ 223 E^60` and
`lvNch μ ≤ 223 · 2^μ` (`lvNch_le_E`, `lvNch_le_pow`), and at `γ_r = lvGr μ = 2^(⌈βμ⌉+12)`:
`γ_r ≤ 8192 E^15`, `⌈log₂ γ_r⌉ + 1 ≤ 2μ`, `cutGran γ_r ≤ 19216 E^3`,
`⌈(H(γ_r) (γ_r + 1)²)^{1/3}⌉ ≤ 11001 E^11` (`lvGr_*`); hence
`(lvNch + 1) F(γ_r) G(γ_r) (H(γ_r) + ⌈log₂ γ_r⌉ + 1) ≤ 2·10^11 κo² μ² E^74`.
The size threshold: `n₀ = 2^30` (`lv_n0`).
-/

namespace Chazelle.Core.DrvLC

@[expose] public section

/-! ## The size threshold -/

variable {μ a b : ℕ}

theorem five_ceilBeta_le (g : ℕ) : 5 * Cost.ceilBeta g ≤ g + 5 := by
  have h := L41.ceilBeta_le_real g
  have : ((5 * Cost.ceilBeta g : ℕ)) ≤ ((g + 5 : ℕ) : ℝ) := by grind
  exact_mod_cast this

/-- **(a)** The levels' size threshold. -/
theorem lv_n0 : ∃ n₀, ∀ n, n₀ ≤ n → 2 ^ (Cost.ceilBeta (topGrade n) + 13) + 200 ≤ n := by
  refine ⟨2 ^ 30 + 2, fun n hn => ?_⟩
  unfold topGrade
  set p := Nat.clog 2 (n - 1) with hp
  have hp30 : 30 ≤ p := by
    by_contra h
    push Not at h
    have h1 : n - 1 ≤ 2 ^ p := auto Nat.le_pow_clog
    have h2 : 2 ^ p ≤ 2 ^ 29 := auto Nat.pow_le_pow_right
    omega
  have hlt : 2 ^ (p - 1) < n - 1 := by
    have := auto Nat.pow_pred_clog_lt_self (b := 2) _ (x := n - 1)
    omega
  have hcb := five_ceilBeta_le p
  have h1 : 2 ^ (Cost.ceilBeta p + 13) ≤ 2 ^ (p - 2) :=
    auto Nat.pow_le_pow_right
  have h3 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
    rw [← pow_succ']; grind
  omega

/-! ## Bounds in `E = 2^(μ/75)` -/

/-- `E = 2^(μ/75)`. -/
noncomputable def E (μ : ℕ) : ℝ := 2 ^ ((μ : ℝ) / 75)

theorem E_pos (μ : ℕ) : 0 < E μ := by unfold E; positivity

theorem E_one_le (μ : ℕ) : 1 ≤ E μ := by exact L41.one_le_E μ

theorem E_pow_nonneg (μ k : ℕ) : 0 ≤ E μ ^ k := pow_nonneg (E_pos μ).le k

theorem E_pow_ge (h : a ≤ b) : E μ ^ a ≤ E μ ^ b := pow_le_pow_right₀ (E_one_le μ) h

/-- `lemma41Nat μ ≥ μ² E^74`. -/
theorem lemma41Nat_ge (μ : ℕ) : μ ^ 2 * E μ ^ 74 ≤ (lemma41Nat μ) := by
  unfold lemma41Nat
  rw [show E μ ^ 74 = 2 ^ ((74 : ℝ) / 75 * μ) by
      unfold E; rw [L41.E_pow]; grind]
  calc μ ^ 2 * 2 ^ ((74 : ℝ) / 75 * μ)
      ≤ μ ^ 2 * ((Nat.clog 2 μ) + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * μ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
    _ ≤ _ := Nat.le_ceil (μ ^ 2 * ((Nat.clog 2 μ) + 1) * (2 : ℝ) ^ ((74 : ℝ) / 75 * μ))

/-- `2^μ = E^75`. -/
theorem two_pow_eq_E (μ : ℕ) : 2 ^ μ = E μ ^ 75 := by
  unfold E; rw [L41.E_pow, ← Real.rpow_natCast]; grind

/-- `E^15 ≤ 2^⌈βμ⌉`. -/
theorem E15_le (μ : ℕ) : E μ ^ 15 ≤ 2 ^ Cost.ceilBeta μ := by
  unfold E; rw [L41.E_pow, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := L41.le_ceilBeta_real μ
  grind

theorem regCap_eq : DrvR.regCap = 130 := rfl

/-- The chord bound times its denominator. -/
theorem lvNch_mul (μ : ℕ) :
    DrvR.lvNch μ * (3 * 2 ^ (Cost.ceilBeta μ + 10) + 1) ≤ 18480 * (20 * 2 ^ μ + 17) := by
  unfold DrvR.lvNch
  exact Nat.div_mul_le_self _ _

/-- `lvNch μ ≤ 223 · 2^μ`. -/
theorem lvNch_le_pow (μ : ℕ) : DrvR.lvNch μ ≤ 223 * 2 ^ μ := by
  have h := lvNch_mul μ
  have h2 : DrvR.lvNch μ * 3072 ≤ DrvR.lvNch μ * (3 * 2 ^ (Cost.ceilBeta μ + 10) + 1) :=
    auto Nat.mul_le_mul_left
  have h3 : 1 ≤ 2 ^ μ := Nat.one_le_two_pow
  omega

/-- `lvNch μ ≤ 223 E^60`. -/
theorem lvNch_le_E (μ : ℕ) : (DrvR.lvNch μ) ≤ 223 * E μ ^ 60 := by
  have hR : (DrvR.lvNch μ) * (3072 * 2 ^ Cost.ceilBeta μ) ≤ 683760 * (2 : ℝ) ^ μ := by
    have h' : ((DrvR.lvNch μ * (3 * 2 ^ (Cost.ceilBeta μ + 10) + 1) : ℕ)) ≤
        ((18480 * (20 * 2 ^ μ + 17) : ℕ) : ℝ) := by exact_mod_cast (lvNch_mul μ)
    push_cast at h'
    have hp : 1 ≤ (2 : ℝ) ^ μ := auto one_le_pow₀
    rw [show 2 ^ (Cost.ceilBeta μ + 10) = 1024 * (2 : ℝ) ^ Cost.ceilBeta μ by
        grind] at h'
    grind
  have h15 := E15_le μ
  have hL : 0 ≤ (DrvR.lvNch μ : ℝ) := Nat.cast_nonneg _
  have hEp : 0 < E μ ^ 15 := pow_pos (E_pos μ) 15
  rw [two_pow_eq_E μ] at hR
  have h2 : (DrvR.lvNch μ) * 3072 ≤ 683760 * E μ ^ 60 := le_of_mul_le_mul_left (by nlinarith) hEp
  grind

/-! ## The oracle costs at `γ_r = lvGr μ` -/

theorem lvGr_clog (μ : ℕ) : Nat.clog 2 (DrvR.lvGr μ) = Cost.ceilBeta μ + 12 := by
  exact auto Nat.clog_pow 2

theorem lvGr_clog_le (h : 15 ≤ μ) : Nat.clog 2 (DrvR.lvGr μ) + 1 ≤ 2 * μ := by
  rw [lvGr_clog]; have := five_ceilBeta_le μ; omega

theorem ceilBeta_real (μ : ℕ) : (Cost.ceilBeta μ) ≤ (μ : ℝ) / 5 + 1 := L41.ceilBeta_le_real μ

/-- `γ_r ≤ 8192 E^15`. -/
theorem lvGr_le_E (μ : ℕ) : (DrvR.lvGr μ) ≤ 8192 * E μ ^ 15 := by
  have h := L41.two_pow_le_E (n := Cost.ceilBeta μ + 12) (lam := μ) (k := 15) (b := 13)
    (by grind [ceilBeta_real])
  have h13 : (2 : ℝ) ^ (13 : ℝ) = 8192 := by norm_num
  unfold DrvR.lvGr E; grind

/-- `H(γ_r) ≤ 19216 E^3`. -/
theorem cutGran_lvGr_le (μ : ℕ) : (cutGran (DrvR.lvGr μ)) ≤ 19216 * E μ ^ 3 := by
  unfold cutGran
  rw [lvGr_clog]
  have h1 := gradeGran_le_real (Cost.ceilBeta μ + 12)
  have h2 := L41.two_pow_le_E (n := Cost.ceilBeta (Cost.ceilBeta μ + 12)) (lam := μ) (k := 3)
    (b := 4) (by grind [ceilBeta_real])
  unfold E
  linarith

/-- `⌈(H(γ_r) (γ_r + 1)²)^{1/3}⌉ ≤ 11001 E^11`. -/
theorem rpow_lvGr_le (μ : ℕ) :
    (rpowCeil (cutGran (DrvR.lvGr μ) * (DrvR.lvGr μ + 1) ^ 2) (1 / 3)) ≤
      11001 * E μ ^ 11 := by
  have hH := cutGran_lvGr_le μ
  have hG := lvGr_le_E μ
  have hG1 : ((DrvR.lvGr μ : ℕ)) + 1 ≤ 8193 * E μ ^ 15 := by
    have : 1 ≤ E μ ^ 15 := one_le_pow₀ (E_one_le μ)
    linarith
  obtain ⟨X, hX⟩ : ∃ X, cutGran (DrvR.lvGr μ) * (DrvR.lvGr μ + 1) ^ 2 = X := by grind
  obtain ⟨Hc, hHc⟩ : ∃ Hc, (cutGran (DrvR.lvGr μ) : ℝ) = Hc := by grind
  obtain ⟨G, hGG⟩ : ∃ G, (DrvR.lvGr μ : ℝ) = G := by grind
  have hXc : X = Hc * (G + 1) ^ 2 := by rw [← hX, ← hHc, ← hGG]; grind
  rw [hHc] at hH
  rw [hGG] at hG1
  rw [hX]
  have hG0 : 0 ≤ G + 1 := by
    grind
  have hH0 : 0 ≤ Hc := by grind
  have hroot : X ^ ((1 : ℝ) / 3) ≤ 11000 * E μ ^ 11 := by
    calc X ^ (1 / 3) ≤ ((11000 * E μ ^ 11) ^ 3) ^ (1 / 3) :=
          auto Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        rw [hXc]
        calc Hc * (G + 1) ^ 2
            ≤ (19216 * E μ ^ 3) * (8193 * E μ ^ 15) ^ 2 := by
              apply auto mul_le_mul hH (pow_le_pow_left₀ hG0 hG1 2) (pow_nonneg hG0 2)
          _ ≤ (11000 * E μ ^ 11) ^ 3 := by
              have := E_pow_nonneg μ 33
              grind)
      _ = 11000 * E μ ^ 11 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := E_pow_nonneg μ 11; linarith)]; norm_num
  unfold rpowCeil
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 3))
  have : 1 ≤ E μ ^ 11 := one_le_pow₀ (E_one_le μ)
  linarith

set_option hygiene false

local macro "have_hc" : tactic => `(tactic| (
    have hc : ((Nat.clog 2 (DrvR.lvGr μ) + 1 : ℕ) : ℝ) ≤ 2 * μ := by
      exact_mod_cast lvGr_clog_le h))

section
variable (κo : ℕ) (h : 15 ≤ μ)
include h

/-- `F(γ_r) ≤ 22003 κo μ E^11`. -/
theorem shCost_lvGr_le :
    (DrvR.shCost κo (DrvR.lvGr μ)) ≤ 22003 * κo * μ * E μ ^ 11 := by
  unfold DrvR.shCost
  have_hc
  have hμ : (15 : ℝ) ≤ μ := by exact_mod_cast h
  have hE : 1 ≤ E μ ^ 11 := one_le_pow₀ (E_one_le μ)
  have hc0 : 0 ≤ ((Nat.clog 2 (DrvR.lvGr μ) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at hc hc0 ⊢
  have h1 : κo * ((Nat.clog 2 (DrvR.lvGr μ)) + 1) *
      (rpowCeil (cutGran (DrvR.lvGr μ) * (DrvR.lvGr μ + 1) ^ 2) ((1 : ℝ) / 3)) ≤
      κo * (2 * μ) * (11001 * E μ ^ 11) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (rpow_lvGr_le μ) (Nat.cast_nonneg _) (by
      have : 0 ≤ (κo : ℝ) * (2 * μ) := by positivity
      omega)
  have h2 : κo ≤ κo * μ * E μ ^ 11 := by
    have : 1 ≤ μ * E μ ^ 11 := by nlinarith
    nlinarith
  nlinarith

/-- `G(γ_r) ≤ 2 κo μ`. -/
theorem cuCost_lvGr_le :
    (DrvR.cuCost κo (DrvR.lvGr μ) : ℝ) ≤ 2 * κo * μ := by
  unfold DrvR.cuCost
  have_hc
  push_cast at hc ⊢
  nlinarith

end

/-- `H(γ_r) + ⌈log₂ γ_r⌉ + 1 ≤ 19516 E^3`. -/
theorem hTerm_le (h : 15 ≤ μ) :
    ((cutGran (DrvR.lvGr μ) + Nat.clog 2 (DrvR.lvGr μ) + 1 : ℕ)) ≤ 19516 * E μ ^ 3 := by
  have_hc
  have hH := cutGran_lvGr_le μ
  have hμE : μ ≤ 150 * E μ := by exact L41.lam_le_E μ
  have hE3 : E μ ≤ E μ ^ 3 := by
    have := E_one_le μ
    calc E μ = E μ ^ 1 := by grind
      _ ≤ E μ ^ 3 := auto pow_le_pow_right₀
  grind

/-! ## The level cost -/

theorem clog_lvNch_le (μ : ℕ) : Nat.clog 2 (4 * DrvR.lvNch μ + 4) ≤ μ + 10 := by
  apply Nat.clog_le_of_le_pow
  have h := lvNch_le_pow μ
  have h1 : 1 ≤ 2 ^ μ := Nat.one_le_two_pow
  have e : 2 ^ (μ + 10) = 1024 * 2 ^ μ := by grind
  omega

/-- **The cost arithmetic of one level (D11).** -/
theorem lvCostSpec : DrvR.LvCostSpec := by
  refine ⟨lv_n0, fun κo => ⟨200000000000 * (κo ^ 2 + 1), fun μ hμ => ?_⟩⟩
  have hμR : (15 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hL := lemma41Nat_ge μ
  have hE60 : E μ ^ 60 ≤ E μ ^ 74 := auto E_pow_ge
  have hμ2 : 1 ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hN := lvNch_le_E μ
  have hN1 : ((DrvR.lvNch μ) + 1) ≤ 224 * E μ ^ 60 := by
    have : 1 ≤ E μ ^ 60 := one_le_pow₀ (E_one_le μ)
    linarith
  refine_script
  · -- the chords
    have := (Nat.cast_le).1 (show (DrvR.lvNch μ) ≤ ((223 * lemma41Nat μ : ℕ) : ℝ) by
        push_cast
        calc (DrvR.lvNch μ) ≤ 223 * E μ ^ 60 := hN
          _ ≤ 223 * (μ ^ 2 * E μ ^ 74) := by nlinarith
          _ ≤ 223 * (lemma41Nat μ) := by linarith)
    exact auto this.trans
  · -- the splice
    have hc := clog_lvNch_le μ
    have := (Nat.cast_le).1 (show (((DrvR.lvNch μ + 1) * (Nat.clog 2 (4 * DrvR.lvNch μ + 4) + 1) : ℕ)) ≤
        ((448 * lemma41Nat μ : ℕ) : ℝ) by
        rw [Nat.cast_mul]
        calc ((DrvR.lvNch μ + 1 : ℕ)) * ((Nat.clog 2 (4 * DrvR.lvNch μ + 4) + 1 : ℕ))
            ≤ (224 * E μ ^ 60) * (2 * μ) := by
              apply mul_le_mul (by grind) (by exact_mod_cast (by omega)) (Nat.cast_nonneg _) (by linarith)
          _ ≤ 448 * (μ ^ 2 * E μ ^ 74) := by
              have a : μ * E μ ^ 60 ≤ μ ^ 2 * E μ ^ 74 :=
                mul_le_mul (by nlinarith) hE60 (E_pow_nonneg μ 60) (by positivity)
              grind
          _ ≤ ((448 * lemma41Nat μ : ℕ)) := by grind)
    exact auto this.trans
  · -- the restoration rounds
    have hF := shCost_lvGr_le κo hμ
    have hP : ((((DrvR.lvNch μ + 1) * DrvR.shCost κo (DrvR.lvGr μ) * DrvR.cuCost κo (DrvR.lvGr μ) *
        (cutGran (DrvR.lvGr μ) + Nat.clog 2 (DrvR.lvGr μ) + 1)) : ℕ)) ≤
        (224 * E μ ^ 60) * (22003 * κo * μ * E μ ^ 11) * (2 * κo * μ) * (19516 * E μ ^ 3) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      apply mul_le_mul _ (hTerm_le hμ) (Nat.cast_nonneg _) (mul_nonneg (auto mul_nonneg (by linarith)) (by positivity))
      apply mul_le_mul _ (cuCost_lvGr_le κo hμ) (Nat.cast_nonneg _) (auto mul_nonneg (by linarith))
      exact auto mul_le_mul _ hF (Nat.cast_nonneg _) (by linarith)
    rw [show (224 * E μ ^ 60) * (22003 * κo * μ * E μ ^ 11) * (2 * κo * μ) *
        (19516 * E μ ^ 3) = 192375925504 * (κo ^ 2 * (μ ^ 2 * E μ ^ 74)) by
        grind] at hP
    have := (Nat.cast_le).1 (show (((DrvR.lvNch μ + 1) * DrvR.shCost κo (DrvR.lvGr μ) * DrvR.cuCost κo (DrvR.lvGr μ) *
        (cutGran (DrvR.lvGr μ) + Nat.clog 2 (DrvR.lvGr μ) + 1) : ℕ)) ≤
        ((200000000000 * (κo ^ 2 * lemma41Nat μ) : ℕ) : ℝ) by
        refine hP.trans ?_
        push_cast
        nlinarith)
    refine this.trans ?_
    grind
