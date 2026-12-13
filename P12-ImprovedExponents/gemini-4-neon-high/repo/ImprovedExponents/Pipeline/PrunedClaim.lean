module

public import ImprovedExponents.Cost8P.Offline
public import ImprovedExponents.PrunedProgram.Wrapper.Program
public import ImprovedExponents.Pipeline.Fits

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp Light Light.Sec4 Real

theorem thinClaimP_gammaX {a b p q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (hc : 10 * b < a) (hp : 1 ≤ p)
    (hθ : 10 * p < 9 * q) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : basePruned ((a : ℝ) / b) < ((r : ℝ) / s) * log 4) {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ : γ < gammaX ((a : ℝ) / b) ((p : ℝ) / q))
    (hε : ε < RcP ((a : ℝ) / b) γ) (hεrs : ε ≤ (s : ℝ) / r) :
    ThinClaim lightModel ε γ (qOf ((p : ℝ) / q)) := by
  obtain ⟨m₁, h₁⟩ := offlineWithinP cShared30 hb hq hc hp hθ hγ0 hγ hε
  obtain ⟨m₂, h₂⟩ := exists_fitsRS hb hq hc hp hθ hr hs hrs
  have hm₀ : 1 ≤ max (max m₁ m₂) 1 := le_max_right _ _
  obtain ⟨hoff, hauxO, hall⟩ :=
    offline32PRoutine_programP ⟨a, b, p, q, max (max m₁ m₂) 1, hb, hq, hc, hp, hθ, hm₀⟩ r s
  exact thinClaimRS_of_offlineWithinT (O := offline32PRoutine _ r s) hr
    (h₂ _ hm₀ ((le_max_right _ _).trans (le_max_left _ _))) ⟨_, rfl⟩ hall hoff hauxO hεrs
    (h₁ _ hm₀ ((le_max_left _ _).trans (le_max_left _ _)))

end ImprovedExponents
