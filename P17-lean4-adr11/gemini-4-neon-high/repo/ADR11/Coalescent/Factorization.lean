module

public import ADR11.Basic
public import ADR11.Coalescent.Forest

@[expose] public section

namespace ADR11

open Finset Real

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def jumpMatrix : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if #(roots F) ≤ 1 then (if G = F then 1 else 0)
    else if G ∈ merges F then (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ else 0

def deathPow : ℕ → ℕ → ℕ → ℝ
  | 0, k, j => if k = j then 1 else 0
  | m + 1, k, j => ((k.choose 2 : ℕ) : ℝ) * (deathPow m (k - 1) j - deathPow m k j)

noncomputable def deathProb (k j : ℕ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * deathPow m k j

theorem jumpMatrix_apply_of_isForest {F : Finset (Finset L)}
    (hk : 2 ≤ #(roots F)) (G : Finset (Finset L)) :
    jumpMatrix F G = if G ∈ merges F then (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ else 0 := by
  simp only [jumpMatrix, ite_eq_right (by omega : ¬ #(roots F) ≤ 1)]

theorem jumpMatrix_pow_succ_apply {F : Finset (Finset L)} (hk : 2 ≤ #(roots F))
    (n : ℕ) (G : Finset (Finset L)) :
    (jumpMatrix ^ (n + 1)) F G =
      (((#(roots F)).choose 2 : ℕ) : ℝ)⁻¹ * ∑ F' ∈ merges F, (jumpMatrix ^ n) F' G := by
  simp [pow_succ', Matrix.mul_apply, jumpMatrix_apply_of_isForest hk, mul_sum]

theorem jumpMatrix_pow_of_card_roots_le_one {F : Finset (Finset L)} (hk : #(roots F) ≤ 1)
    (n : ℕ) (G : Finset (Finset L)) :
    (jumpMatrix ^ n) F G = if G = F then 1 else 0 := by
  induction n with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ n ih => simp [pow_succ', Matrix.mul_apply, jumpMatrix, hk, ih]

theorem jumpMatrix_pow_nonneg (n : ℕ) (F G : Finset (Finset L)) : 0 ≤ (jumpMatrix ^ n) F G := by
  induction n generalizing F with
  | zero => simp [Matrix.one_apply]; split_ifs <;> positivity
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun F' _ => mul_nonneg (by unfold jumpMatrix; split_ifs <;> positivity) (ih F')

theorem jumpMatrix_pow_support {F G : Finset (Finset L)} (hF : IsForest F) {n : ℕ}
    (h : (jumpMatrix ^ n) F G ≠ 0) :
    IsForest G ∧ F ⊆ G ∧ lineages G = lineages F ∧
      #(roots G) = if n < #(roots F) then #(roots F) - n else min (#(roots F)) 1 := by
  induction n generalizing F with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    subst h; exact ⟨hF, subset_rfl, rfl, by split_ifs <;> omega⟩
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨F', -, hF'⟩ := exists_ne_zero_of_sum_ne_zero h
    have hJ := left_ne_zero_of_mul hF'; have hJn := right_ne_zero_of_mul hF'
    by_cases hk : #(roots F) ≤ 1
    · have : F' = F := by simp [jumpMatrix, hk] at hJ; exact hJ
      subst this; obtain ⟨h1, h2, h3, h4⟩ := ih hF hJn
      exact ⟨h1, h2, h3, by rw [h4]; split_ifs <;> omega⟩
    · have hmem : F' ∈ merges F := by simp [jumpMatrix, hk] at hJ; exact hJ.1
      obtain ⟨hF'f, hcard, hsub, -, hlin⟩ := hF.of_mem_merges hmem
      obtain ⟨h1, h2, h3, h4⟩ := ih hF'f hJn
      exact ⟨h1, hsub.trans h2, h3.trans hlin, by rw [h4]; split_ifs <;> omega⟩

theorem deathPow_succ (m k j : ℕ) :
    deathPow (m + 1) k j = ((k.choose 2 : ℕ) : ℝ) * (deathPow m (k - 1) j - deathPow m k j) := rfl

theorem deathPow_eq_zero_of_lt {k j : ℕ} (h : k < j) (m : ℕ) : deathPow m k j = 0 := by
  induction m generalizing k with
  | zero => simp [deathPow, h.ne]
  | succ m ih => rw [deathPow_succ, ih (by omega), ih h]; ring

theorem deathPow_self (m k : ℕ) : deathPow m k k = (-((k.choose 2 : ℕ) : ℝ)) ^ m := by
  induction m with
  | zero => simp [deathPow]
  | succ m ih =>
    rw [deathPow_succ, ih]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [deathPow_eq_zero_of_lt (by omega)]; ring

private theorem fact_abs_deathPow_le (m k j : ℕ) :
    |deathPow m k j| ≤ (2 * ((k.choose 2 : ℕ) : ℝ)) ^ m := by
  induction m generalizing k with
  | zero => simp only [deathPow, pow_zero]; split_ifs <;> simp
  | succ m ih =>
    rw [deathPow_succ, abs_mul, pow_succ, abs_of_nonneg (by positivity)]
    have hc : (((k - 1).choose 2 : ℕ) : ℝ) ≤ ((k.choose 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.choose_le_choose 2 (Nat.sub_le k 1))
    have h1 : |deathPow m (k - 1) j| ≤ (2 * ((k.choose 2 : ℕ) : ℝ)) ^ m :=
      (ih (k - 1)).trans (pow_le_pow_left₀ (by positivity) (by linarith) m)
    have h2 := ih k
    have h3 := mul_le_mul_of_nonneg_left (abs_sub (deathPow m (k - 1) j) (deathPow m k j)) (by positivity : (0 : ℝ) ≤ (k.choose 2 : ℕ))
    nlinarith

theorem hasSum_deathProb (k j : ℕ) (t : ℝ) :
    HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ) * deathPow m k j) (deathProb k j t) := by
  refine (Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (|t| * (2 * ((k.choose 2 : ℕ) : ℝ)))) fun m => ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
  gcongr; exact fact_abs_deathPow_le m k j

theorem hasSum_exp_mul (x t : ℝ) :
    HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ) * x ^ m) (Real.exp (x * t)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (x * t); rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun m => by rw [mul_pow]; ring

theorem deathProb_self (k : ℕ) (t : ℝ) :
    deathProb k k t = exp (-(((k.choose 2 : ℕ) : ℝ) * t)) := by
  rw [← neg_mul]; refine HasSum.tsum_eq ?_; simp_rw [deathPow_self]; exact hasSum_exp_mul _ t

theorem deathProb_eq_zero_of_lt {k j : ℕ} (h : k < j) (t : ℝ) : deathProb k j t = 0 := by
  simp [deathProb, deathPow_eq_zero_of_lt h]

set_option backward.isDefEq.respectTransparency false in
theorem hasSum_exp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ))⁻¹ * (A ^ n) i j) (NormedSpace.exp A i j) := by
  open scoped Matrix.Norms.Operator in
  simpa using Pi.hasSum.mp (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A) i) j

theorem kingmanGenerator_pow_apply {F : Finset (Finset L)} (hF : IsForest F) (m : ℕ)
    (G : Finset (Finset L)) :
    (kingmanGenerator ^ m) F G =
      deathPow m (#(roots F)) (#(roots G)) * (jumpMatrix ^ (#(roots F) - #(roots G))) F G := by
  induction m generalizing F with
  | zero => simp [Matrix.one_apply, deathPow]; split_ifs <;> simp_all
  | succ m ih =>
    rw [pow_succ', hF.kingmanGenerator_mul_apply, ih hF]
    have hmerge F' (hF' : F' ∈ merges F) : (kingmanGenerator ^ m) F' G =
        deathPow m (#(roots F) - 1) (#(roots G)) * (jumpMatrix ^ (#(roots F) - 1 - #(roots G))) F' G := by
      obtain ⟨hF'f, hc, -⟩ := hF.of_mem_merges hF'; rw [ih hF'f, show #(roots F') = #(roots F) - 1 by omega]
    rw [sum_congr rfl hmerge, ← mul_sum, deathPow_succ]
    by_cases hk : #(roots F) ≤ 1
    · rw [Nat.choose_eq_zero_of_lt (by omega), eq_empty_of_forall_notMem fun _ hG =>
        let ⟨A, hA, B, hB, hAB, _⟩ := mem_merges.1 hG; hAB (card_le_one.1 hk A hA B hB)]; simp
    · by_cases hjk : #(roots G) < #(roots F)
      · have hstep := jumpMatrix_pow_succ_apply (by omega : 2 ≤ #(roots F)) (#(roots F) - 1 - #(roots G)) G
        rw [show #(roots F) - 1 - #(roots G) + 1 = #(roots F) - #(roots G) by omega] at hstep
        have hC : (((#(roots F)).choose 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        rw [hstep]; field_simp; ring
      · rw [deathPow_eq_zero_of_lt (by omega : #(roots F) - 1 < #(roots G))]; ring

theorem kingmanTransition_apply {F : Finset (Finset L)} (hF : IsForest F) (t : ℝ)
    (G : Finset (Finset L)) :
    kingmanTransition t F G =
      deathProb (#(roots F)) (#(roots G)) t * (jumpMatrix ^ (#(roots F) - #(roots G))) F G :=
  (hasSum_exp_apply (t • kingmanGenerator (L := L)) F G).unique
    (((hasSum_deathProb (#(roots F)) (#(roots G)) t).mul_right _).congr_fun fun n => by
      rw [smul_pow, Matrix.smul_apply, kingmanGenerator_pow_apply hF, smul_eq_mul]; ring)

theorem kingmanTransition_zero : kingmanTransition (L := L) 0 = 1 := by simp [kingmanTransition]

theorem kingmanTransition_add (s t : ℝ) :
    kingmanTransition (L := L) (s + t) = kingmanTransition s * kingmanTransition t := by
  unfold kingmanTransition; rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

theorem kingmanTransition_of_card_roots_le_one {F : Finset (Finset L)} (hF : IsForest F)
    (hk : #(roots F) ≤ 1) (t : ℝ) (G : Finset (Finset L)) :
    kingmanTransition t F G = if G = F then 1 else 0 := by
  rw [kingmanTransition_apply hF]
  rcases eq_or_ne G F with rfl | hG
  · simp [deathProb_self, Nat.choose_eq_zero_of_lt (by omega : #(roots G) < 2)]
  · rw [jumpMatrix_pow_of_card_roots_le_one hk, ite_eq_right hG, mul_zero]

theorem kingmanTransition_nonneg {t : ℝ} (ht : 0 ≤ t) (F G : Finset (Finset L)) :
    0 ≤ kingmanTransition t F G := by
  set Q := kingmanGenerator (L := L)
  set c : ℝ := ∑ F : Finset (Finset L), (((#(roots F)).choose 2 : ℕ) : ℝ)
  set P := Q + c • (1 : Matrix _ _ ℝ)
  have hP F G : 0 ≤ P F G := by
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Q, kingmanGenerator]
    rcases eq_or_ne G F with rfl | h
    · simp only [ite_true, mul_one]
      linarith [Finset.single_le_sum (f := fun F : Finset (Finset L) => (((#(roots F)).choose 2 : ℕ) : ℝ))
        (fun _ _ => by positivity) (mem_univ G)]
    · simp only [ite_eq_right h, ite_eq_right h.symm, mul_zero, add_zero]; split_ifs <;> positivity
  have hPn (n : ℕ) : ∀ F G, 0 ≤ (P ^ n) F G := by
    induction n with
    | zero => intro F G; simp [Matrix.one_apply]; split_ifs <;> positivity
    | succ n ih => intro F G; rw [pow_succ', Matrix.mul_apply]; exact sum_nonneg fun F' _ => mul_nonneg (hP F F') (ih F' G)
  have hexpP F G : 0 ≤ NormedSpace.exp (t • P) F G :=
    (hasSum_exp_apply (t • P) F G).nonneg fun n => by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht n) (hPn n F G))
  have hsplit : t • Q = t • P + (-(t * c)) • (1 : Matrix _ _ ℝ) := by
    simp [P, smul_add, smul_smul, add_assoc]
  show 0 ≤ NormedSpace.exp (t • Q) F G
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    show (-(t * c)) • (1 : Matrix _ _ ℝ) = Matrix.diagonal (fun _ => -(t * c)) by ext i j; simp [Matrix.diagonal, Matrix.one_apply],
    Matrix.exp_diagonal, Matrix.mul_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  exact mul_nonneg (hexpP F G) (by positivity)

private theorem fact_sum_kingmanGenerator_pow {F : Finset (Finset L)} (hF : IsForest F) (n : ℕ) :
    ∑ G, (kingmanGenerator ^ n) F G = if n = 0 then 1 else 0 := by
  induction n generalizing F with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp_rw [pow_succ', Matrix.mul_apply]; rw [sum_comm]; simp_rw [← mul_sum]
    rw [hF.sum_kingmanGenerator_mul, ih hF, sum_congr rfl fun F' hF' => ih (hF.of_mem_merges hF').1,
      sum_const, hF.card_merges, nsmul_eq_mul, ite_eq_right (Nat.succ_ne_zero n)]; ring

theorem kingmanTransition_sum {F : Finset (Finset L)} (hF : IsForest F) (t : ℝ) :
    ∑ G, kingmanTransition t F G = 1 :=
  (hasSum_sum fun G _ => hasSum_exp_apply (t • kingmanGenerator (L := L)) F G).unique
    ((hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n => by
      simp_rw [smul_pow, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_sum,
        fact_sum_kingmanGenerator_pow hF]; cases n <;> simp)

end ADR11
