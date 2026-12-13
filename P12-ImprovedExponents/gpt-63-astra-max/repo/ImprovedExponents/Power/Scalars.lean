module
public import ImprovedExponents.Power.Fixed

/-! Two scalar routines for the parameters. Iterating v ↦ b*v + a until v exceeds
n gives both the logarithm to base `radix` and the number of pieces. -/
@[expose] public section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light

namespace Sub
numbered_from 0 power bound
end Sub

def powerBody :=
  2 ≔ 1 ;; .for 3 (v 1) (2 ≔ v 2 *' v 0) ;; 0 ≔ v 2

def boundBody :=
  4 ≔ 0 ;; .while (v 1 <' v 0 +' 1) (1 ≔ v 1 *' v 2 +' v 3 ;; 4 ≔ v 4 +' 1) ;; 0 ≔ v 4

variable {P : Program} {lim : Limits} {d : ℕ} {μ : Memory} {n b k : ℕ}

theorem power_meets (hp : P[Sub.power]? = some powerBody) (hb : 0 < b)
    (hk : k ≤ lim.word) (hpow : ↑(b^k:ℕ) ≤ lim.word) :
    Meets lim P Sub.power d [b,k] μ (k*20+20) fun r ν => r = ↑(b^k:ℕ) ∧ ν = μ := by
  have : 0 < b^k := Nat.pow_pos hb
  refine .of_body hp ?_
  light_set 1
  refine Ends.next _ (Ends.for (fun i σ => σ = ⟨frame [b,k,(b^i:ℕ),i],μ⟩) k 4
    (by simp [update_frame_setLocal]) ?_ ?_ ?_ (hT := le_rfl)) (by light_time)
  · rintro i _ hi - rfl
    have h : b^(i+1) ≤ b^k := Nat.pow_le_pow_right hb hi
    have : (b:ℤ)^i*b = ↑(b^(i+1):ℕ) := by simp [pow_succ]
    light_set ((b^i:ℕ)*b:ℕ)
    simp [pow_succ,update_frame_setLocal]
  · rintro _ - rfl
    light_set (b^k:ℕ)
    simp
  · rintro _ _ _ _ rfl; simp

theorem bound_meets (hp : P[Sub.bound]? = some boundBody) (f : ℕ → ℕ) (a : ℕ)
    (hstep : ∀ i, f (i+1) = f i * b + a) (h : ∀ i < k, f i ≤ n) (ht : n < f k)
    (hk : k ≤ lim.word) (hn : ↑(n+1:ℕ) ≤ lim.word) (hf : ↑(n*b+a:ℕ) ≤ lim.word) :
    Meets lim P Sub.bound d [n,f 0,b,a] μ (k*20+20) fun r ν => r = k ∧ ν = μ := by
  refine .of_body hp ?_
  light_set 0
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [n,f i,b,a,i],μ⟩) k
    (by simp [update_frame_setLocal]) ?_ ?_ le_rfl)
  · rintro i _ hi rfl
    have := h i hi
    have := Nat.mul_le_mul_right b this
    rw [hstep]
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  · rintro _ rfl
    refine ⟨by light_side,by light_side,?_⟩
    light_set k
    simp
end ImprovedExponents.Batch
