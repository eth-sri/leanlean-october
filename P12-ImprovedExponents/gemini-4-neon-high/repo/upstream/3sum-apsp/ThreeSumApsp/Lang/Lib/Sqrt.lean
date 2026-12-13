module

public import ThreeSumApsp.Lang.Tactics
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def sqrtBody : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;;
  .while (v 2 ≤' v 0) (.set 2 (v 2 +' k 2 *' v 1 +' k 3) ;; .set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

@[simp] def sqrtTime (K : ℕ) : ℕ := 18 * Nat.sqrt K + 12

theorem sqrt_meets {p K : ℕ} (hp : P[p]? = some sqrtBody) (μ : ℕ → ℤ)
    (hword : ((3 * K + 4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [K] μ (sqrtTime K) fun r μ' => r = (Nat.sqrt K : ℤ) ∧ μ' = μ := by
  have hle := Nat.sqrt_le K; have hlt := Nat.lt_succ_sqrt K; have hself := Nat.sqrt_le_self K
  refine .of_body hp ?_; unfold sqrtBody sqrtTime
  light_set 0; light_set 1
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [K, i, ((i + 1) * (i + 1) : ℕ)], μ⟩)
    (Nat.sqrt K) (by simp) ?_ ?_ le_rfl)
  · rintro i _ hi rfl
    have hsq : (i + 1) * (i + 1) ≤ Nat.sqrt K * Nat.sqrt K := Nat.mul_le_mul (by omega) (by omega)
    rw [show (i + 1 + 1) * (i + 1 + 1) = (i + 1) * (i + 1) + 2 * i + 3 by ring]
    generalize (i + 1) * (i + 1) = q at hsq
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  · rintro _ rfl; generalize (Nat.sqrt K + 1) * (Nat.sqrt K + 1) = q at hlt
    refine ⟨by light_side, by light_side, ?_⟩; light_set (Nat.sqrt K); exact ⟨rfl, rfl⟩

end Light
