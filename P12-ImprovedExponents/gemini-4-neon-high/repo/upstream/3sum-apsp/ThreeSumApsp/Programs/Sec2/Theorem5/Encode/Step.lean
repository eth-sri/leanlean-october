module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

def encStepAdd : Stmt :=
  .set 6 (v 6 +' M (v 4 +' k 7 *' v 3 +' v 7) *' M (v 0 +' v 7 *' v 2 +' v 5))

def encStepCell : Stmt := .set 6 (k 0) ;; .for 7 (k 7) encStepAdd ;; .store (v 1 +' v 5) (v 6)

def encStepBody : Stmt := .for 5 (v 2) encStepCell

def encStepVal (μ : ℕ → ℤ) (src lam tab n j s : ℕ) : ℤ :=
  ∑ i ∈ range s, μ (tab + 7 * lam + i) * μ (src + i * n + j)

structure EncStepPre (lim : Limits) (μ : ℕ → ℤ) (src dst n lam tab : ℕ) (V : ℤ) : Prop where
  std : Std lim
  tab_le : tab + 7 * lam + 7 ≤ dst
  src_le : src + 7 * n ≤ dst
  dst_le : dst + n ≤ lim.space
  coef : ∀ i < 7, -1 ≤ μ (tab + 7 * lam + i) ∧ μ (tab + 7 * lam + i) ≤ 1
  vals : ∀ i < 7 * n, -V ≤ μ (src + i) ∧ μ (src + i) ≤ V
  word_bound : 7 * V ≤ lim.word

theorem enc_coef_mul_bound {x y V : ℤ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -V ≤ y ∧ y ≤ V) :
    -V ≤ x * y ∧ x * y ≤ V := by
  have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl | rfl <;> constructor <;> omega

theorem enc_sum_bound {f : ℕ → ℤ} {V : ℤ} (s : ℕ) (h : ∀ i < s, -V ≤ f i ∧ f i ≤ V) :
    -(s * V) ≤ ∑ i ∈ range s, f i ∧ ∑ i ∈ range s, f i ≤ s * V := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := ih fun i hi => h i (by omega); have := h s (by omega)
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]; omega

def tEncStep (n : ℕ) : ℕ := 217 * n + 6

theorem encStep_meets {lim : Limits} {P : Program} {d p src dst n lam tab : ℕ} {μ : ℕ → ℤ} {V : ℤ}
    (hp : P[p]? = some encStepBody) (pre : EncStepPre lim μ src dst n lam tab V) :
    Meets lim P p d [src, dst, n, lam, tab] μ (tEncStep n) fun _ μ' =>
      (∀ j < n, μ' (dst + j) = encStepVal μ src lam tab n j 7) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp ?_
  light_facts pre pre.std
  refine Ends.forShape (fun j (s : ℤ × ℤ) μ' => ⟨frame [src, dst, n, lam, tab, j, s.1, s.2], μ'⟩)
    (fun j μ' => μ' = wrote μ dst (fun c => encStepVal μ src lam tab n c 7) j) n 209 (0, 0) wrote_zero.symm
    (fun j s _ hj hμ => ?_)
    (fun _ _ hμ => by subst hμ; dsimp only; exact ⟨fun _ hj => wrote_done hj, sameOutside_wrote le_rfl⟩)
    (by rw [update_frame_setLocal, ← frame_append_zeros _ 2]; rfl) (hT := by simp [tEncStep]; omega)
  subst hμ
  set μ' := wrote μ dst (fun c => encStepVal μ src lam tab n c 7) j
  have same : SameOutside μ μ' dst n := sameOutside_wrote hj.le
  have hcoef' : ∀ i < 7, μ' (tab + 7 * lam + i) = μ (tab + 7 * lam + i) := fun _ _ => same _ (by omega)
  have hvals' : ∀ i < 7 * n, μ' (src + i) = μ (src + i) := fun _ _ => same _ (by omega)
  have hvalEq : ∀ s ≤ 7, encStepVal μ' src lam tab n j s = encStepVal μ src lam tab n j s := fun s hs =>
    Finset.sum_congr rfl fun i hi => by
      have hi7 : i < 7 := by have := Finset.mem_range.1 hi; omega
      have := Nat.mul_add_lt_mul hi7 hj
      rw [hcoef' i hi7, Nat.add_assoc src, hvals' _ this]
  have hsumB : ∀ s ≤ 7, -(s * V) ≤ encStepVal μ' src lam tab n j s ∧ encStepVal μ' src lam tab n j s ≤ s * V := fun s hs => by
    rw [hvalEq s hs]
    exact enc_sum_bound s fun i hi => by
      have hv := pre.vals (i * n + j) (Nat.mul_add_lt_mul (by omega) hj); rw [← Nat.add_assoc] at hv
      exact enc_coef_mul_bound (pre.coef i (by omega)) hv
  unfold encStepCell; light_set 0
  refine Ends.next 202 (Ends.for (fun r σ => σ = ⟨frame [src, dst, n, lam, tab, j, encStepVal μ' src lam tab n j r, r], μ'⟩)
    7 encStepAdd.blockCost (by simp [update_frame_setLocal, encStepVal])
    (fun r _ hr _ hσ => by
      subst hσ; have hlt : r * n + j < 7 * n := Nat.mul_add_lt_mul hr hj
      have hsum := hsumB r (by omega); have hnext := hsumB (r + 1) (by omega)
      have hnew : -V ≤ μ' (tab + 7 * lam + r) * μ' (src + r * n + j) ∧ μ' (tab + 7 * lam + r) * μ' (src + r * n + j) ≤ V := by
        rw [hcoef' r hr, Nat.add_assoc src, hvals' _ hlt]
        have hv := pre.vals (r * n + j) hlt; exact enc_coef_mul_bound (pre.coef r hr) hv
      have hsV : ((r + 1 : ℕ) : ℤ) * V ≤ 7 * V :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by have := pre.vals 0 (by omega); omega)
      have hcoefA : ((tab : ℤ) + 7 * lam + r).toNat = tab + 7 * lam + r := by omega
      have hcellA : ((src : ℤ) + r * n + j).toNat = src + r * n + j := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
      have hprod : ((r * n : ℕ) : ℤ) = r * n := Nat.cast_mul r n
      unfold encStepAdd
      refine Ends.setTo (encStepVal μ' src lam tab n j (r + 1)) ⟨by simp, by simp [update_frame_setLocal]⟩ ?_
      simp only [encStepVal] at hnext ⊢; rw [Finset.sum_range_succ] at hnext ⊢
      simp [Limits.Addr, abs_le, hcoefA, hcellA, -abs_mul]; omega)
    (fun _ _ hσ => by
      subst hσ; rw [hvalEq 7 le_rfl]
      light_store (dst + j) (encStepVal μ src lam tab n j 7)
      exact ⟨(encStepVal μ src lam tab n j 7, (7 : ℕ)), _, rfl, wrote_succ⟩)
    (fun _ _ _ _ hσ => hσ ▸ by light_side) (by omega) (by simp [encStepAdd]))

end Light.Sec2
