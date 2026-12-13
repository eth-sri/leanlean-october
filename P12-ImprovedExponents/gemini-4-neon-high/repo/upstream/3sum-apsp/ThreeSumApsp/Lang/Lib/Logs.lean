module

public import ThreeSumApsp.Lang.Tactics
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def log2Body : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 2) ;;
  .while (v 2 ≤' v 0) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

@[simp] def log2Time (x : ℕ) : ℕ := 14 * Nat.log 2 x + 12

theorem log2_meets {p x : ℕ} (hp : P[p]? = some log2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (log2Time x) fun r μ' => r = (Nat.log 2 x : ℤ) ∧ μ' = μ := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  refine .of_body hp ?_; unfold log2Body log2Time
  light_set 0; light_set 2
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ (i + 1) : ℕ)], μ⟩)
    (Nat.log 2 x) (by simp) ?_ ?_ le_rfl)
  · rintro i _ hi rfl
    have hle : 2 ^ (i + 1) ≤ x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by rintro rfl; simp at hi))
    have hix : i < x := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num))
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hle)
    rw [show 2 ^ (i + 1 + 1) = 2 ^ (i + 1) + 2 ^ (i + 1) by ring]; generalize 2 ^ (i + 1) = q at hle
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  · rintro _ rfl; generalize 2 ^ (Nat.log 2 x + 1) = q at hlt
    refine ⟨by light_side, by light_side, ?_⟩; light_set (Nat.log 2 x); exact ⟨rfl, rfl⟩

def clog2Body : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;;
  .while (v 2 <' v 0) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

@[simp] def clog2Time (x : ℕ) : ℕ := 12 * Nat.clog 2 x + 10

theorem clog2_meets {p x : ℕ} (hp : P[p]? = some clog2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (clog2Time x) fun r μ' => r = (Nat.clog 2 x : ℤ) ∧ μ' = μ := by
  have hle : x ≤ 2 ^ Nat.clog 2 x := Nat.le_pow_clog (by norm_num) x
  refine .of_body hp ?_; unfold clog2Body clog2Time
  light_set 0; light_set 1
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ i : ℕ)], μ⟩)
    (Nat.clog 2 x) (by simp) ?_ ?_ le_rfl)
  · rintro i _ hi rfl
    have hlt : 2 ^ i < x := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hix : i < x := lt_trans (Nat.lt_pow_self (by norm_num)) hlt
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring]; generalize 2 ^ i = q at hlt
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  · rintro _ rfl; generalize 2 ^ Nat.clog 2 x = q at hle
    refine ⟨by light_side, by light_side, ?_⟩; light_set (Nat.clog 2 x); exact ⟨rfl, rfl⟩

def halfBody : Stmt :=
  .set 1 (k 0) ;; .while (v 1 +' v 1 <' v 0) (.set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

@[simp] def halfTime (h : ℕ) : ℕ := 10 * ((h + 1) / 2) + 10

theorem half_meets {p h : ℕ} (hp : P[p]? = some halfBody) (μ : ℕ → ℤ)
    (hword : ((h + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [h] μ (halfTime h) fun r μ' => r = (((h + 1) / 2 : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_; unfold halfBody halfTime; light_set 0
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [h, i], μ⟩) ((h + 1) / 2) (by simp)
    (fun _ _ _ h => h ▸ ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩)
    ?_ le_rfl)
  rintro _ rfl; refine ⟨by light_side, by light_side, ?_⟩; light_set ((h + 1) / 2 : ℕ); exact ⟨rfl, rfl⟩

end Light
