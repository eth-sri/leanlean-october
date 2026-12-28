module

public import Chazelle.Auto
public import Chazelle.Core.MergeAsmCost
public import Chazelle.Core.SortRam

/-!
# WP-F fusion assembly, part 26: cost arithmetic of the fusion

With `S = K₁ + K₂ + 1` and `Y = F γ + ⌈log₂ S⌉ + 1`, every stage of the fusion costs
`O((κ_sweep D + κ_build + 1) · S · Y)` (`piece_le`, `nlog_le`, `fuse_total`).
-/

namespace Chazelle.Core.FuseAsm

open MergeAsm

@[expose] public section

variable {κB D K₁ K₂ L₀ L₁ Kc Kd Fg k₁ k₂ k₃ k₄ k₅ k₆ k₇ L L' K K' : ℕ}

theorem piece_le (κ T S Fg : ℕ) (hT : T ≤ 8 * S) :
    κ * T * (Fg + Nat.clog 2 T + 1) ≤ 32 * κ * (S * (Fg + Nat.clog 2 S + 1)) := by
  have hc : Nat.clog 2 T ≤ 3 + Nat.clog 2 S := (clog_mono hT).trans (clog_8 S)
  calc κ * T * (Fg + Nat.clog 2 T + 1) ≤ κ * (8 * S) * (4 * (Fg + Nat.clog 2 S + 1)) :=
        auto Nat.mul_le_mul (Nat.mul_le_mul le_rfl hT)
    _ = 32 * κ * (S * (Fg + Nat.clog 2 S + 1)) := by ring

theorem nlog_le (K S Fg : ℕ) (hK : K ≤ 8 * S) :
    K * (Nat.clog 2 K + 1) ≤ 32 * (S * (Fg + Nat.clog 2 S + 1)) := by
  have := piece_le 1 K S Fg hK
  grind

/-- The cost bound of the fusion. -/
def fuseκ (κs : ℕ → ℕ) (κB : ℕ) (D : ℕ) : ℕ := 400000 * (κs D + κB + 1)

/-- **The total cost of the fusion.** -/
theorem fuse_total {κs : ℕ → ℕ}
    (hL₀ : L₀ ≤ 2 * K₁ + 5) (hL₁ : L₁ ≤ 2 * K₂ + 3) (hKc : Kc ≤ L₀ + L₁) (hKd : Kd ≤ Kc)
    (h₁ : k₁ ≤ 22 * K₁ + 200000)
    (h₂ : k₂ ≤ 13 + κs D * (K₁ + K₂ + L₀ + 1) * (Fg + Nat.clog 2 (K₁ + K₂ + L₀ + 1) + 1))
    (h₃ : k₃ ≤ 22 * K₂ + 120000)
    (h₄ : k₄ ≤ 13 + κs D * (K₁ + K₂ + L₁ + 1) * (Fg + Nat.clog 2 (K₁ + K₂ + L₁ + 1) + 1))
    (h₅ : k₅ ≤ 24 * (L₀ + L₁) + 20)
    (h₆ : k₆ ≤ 2 + (SortR.sortCost 40 Kc + 70 * Kc + 30))
    (h₇ : k₇ ≤ 40 + κB * (Kd * (Nat.clog 2 Kd + 1) + 1)) :
    k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + k₇))))) ≤
      fuseκ κs κB D * (K₁ + K₂ + 1) * (Fg + Nat.clog 2 (K₁ + K₂ + 1) + 1) := by
  obtain ⟨S, hS⟩ : ∃ S, S = K₁ + K₂ + 1 := by grind
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Fg + Nat.clog 2 S + 1 := by grind
  rw [← hS, ← hY]
  have p₂ := auto piece_le (κs D) (K₁ + K₂ + L₀ + 1) S Fg
  have p₄ := auto piece_le (κs D) (K₁ + K₂ + L₁ + 1) S Fg
  have p₆ := auto nlog_le Kc S Fg
  have p₇ := auto nlog_le Kd S Fg
  rw [← hY] at p₂ p₄ p₆ p₇
  obtain ⟨SY, hSY⟩ : ∃ x, x = S * Y := by grind
  rw [← hSY] at p₂ p₄ p₆ p₇
  have hS1 : S ≤ SY := by rw [hSY]; exact auto Nat.le_mul_of_pos_right
  unfold SortR.sortCost at h₆
  have e7 : κB * (Kd * (Nat.clog 2 Kd + 1) + 1) ≤ κB * (32 * SY + 1) :=
    auto Nat.mul_le_mul
  have e7' : κB * (32 * SY + 1) ≤ 33 * (κB * SY) := by nlinarith
  obtain ⟨A, hA⟩ : ∃ x, x = κs D * SY := by grind
  obtain ⟨B, hB⟩ : ∃ x, x = κB * SY := by grind
  rw [show 32 * κs D * SY = 32 * A by grind] at p₂ p₄
  have goal : fuseκ κs κB D * S * Y = 400000 * A + 400000 * B + 400000 * SY := by
    grind [fuseκ]
  omega

theorem sweepc_mono (κ A Fg : ℕ) (h : L ≤ L') :
    κ * (A + L + 1) * (Fg + Nat.clog 2 (A + L + 1) + 1) ≤
      κ * (A + L' + 1) * (Fg + Nat.clog 2 (A + L' + 1) + 1) :=
  Nat.mul_le_mul (auto Nat.mul_le_mul)
    (by have := clog_mono (show A + L + 1 ≤ A + L' + 1 by omega); omega)

section
variable (κ : ℕ) (h : K ≤ K')
include h

theorem nlogc_mono :
    κ * (K * (Nat.clog 2 K + 1) + 1) ≤ κ * (K' * (Nat.clog 2 K' + 1) + 1) :=
  Nat.mul_le_mul le_rfl (by
    have := clog_mono h
    have := Nat.mul_le_mul h (show Nat.clog 2 K + 1 ≤ Nat.clog 2 K' + 1 by omega)
    omega)

theorem sortc_mono :
    SortR.sortCost κ K ≤ SortR.sortCost κ K' := by
  exact nlogc_mono _ h
