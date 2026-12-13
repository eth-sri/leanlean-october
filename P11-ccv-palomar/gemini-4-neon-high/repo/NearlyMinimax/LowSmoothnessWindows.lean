module

public import NearlyMinimax.LowSmoothnessPrior

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace NearlyMinimax

attribute [local instance] Classical.propDecidable

def clampUnit (x : ℝ) : ℝ := min 1 (max 0 x)
def gridTent (k : ℕ) (j : Fin (k + 1)) (x : ℝ) : ℝ := max 0 (1 - |(k : ℝ) * clampUnit x - j.val|)
def gridTentEnergy (k : ℕ) (x : ℝ) : ℝ := ∑ j : Fin (k + 1), gridTent k j x ^ 2
def gridWindow (k : ℕ) (j : Fin (k + 1)) (x : ℝ) : ℝ := gridTent k j x / Real.sqrt (gridTentEnergy k x)

def gridTensorWindow (d k : ℕ) (j : Fin d → Fin (k + 1)) (x : Covariate d) : ℝ := ∏ i, gridWindow k (j i) (x i)
def gridPriorField (d k : ℕ) (η : ℝ) (ξ : (Fin d → Fin (k + 1)) → Fin 3) (x : Covariate d) : ℝ :=
  η * ∑ j, gridTensorWindow d k j x * ternaryValue 1 (ξ j)
def gridPatch (d k : ℕ) (j : Fin d → Fin (k + 1)) : Set (Covariate d) :=
  {x | ∀ i, |(k : ℝ) * clampUnit (x i) - (j i).val| ≤ 1}

private lemma clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma gridTent_le_one (k : ℕ) (j : Fin (k + 1)) (x : ℝ) : gridTent k j x ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg ((k : ℝ) * clampUnit x - j.val)])

private lemma gridTentEnergy_lower (k : ℕ) (x : ℝ) : (1 / 4 : ℝ) ≤ gridTentEnergy k x := by
  let t := (k : ℝ) * clampUnit x
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1
  have htk : t ≤ k := by simpa [t] using mul_le_mul_of_nonneg_left (clampUnit_mem x).2 (Nat.cast_nonneg k)
  let j := Nat.floor (t + 1 / 2)
  have hfloor : (j : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have hlt : t + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjk : j ≤ k := by
    by_contra h
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : k + 1 ≤ j)
    linarith
  have hj : (1 / 2 : ℝ) ≤ gridTent k ⟨j, by omega⟩ x :=
    le_trans (by have : |t - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩; dsimp [t] at this; linarith) (le_max_right _ _)
  exact (show (1 / 4 : ℝ) ≤ gridTent k ⟨j, by omega⟩ x ^ 2 by nlinarith).trans
    (Finset.single_le_sum (fun i _ => sq_nonneg (gridTent k i x)) (Finset.mem_univ _))

private lemma gridTentEnergy_pos (k : ℕ) (x : ℝ) : 0 < gridTentEnergy k x :=
  lt_of_lt_of_le (by norm_num) (gridTentEnergy_lower k x)

private lemma gridWindow_square_partition (k : ℕ) (x : ℝ) : (∑ j : Fin (k + 1), gridWindow k j x ^ 2) = 1 := by
  simp only [gridWindow, div_pow, Real.sq_sqrt (gridTentEnergy_pos k x).le, ← Finset.sum_div]
  exact div_self (gridTentEnergy_pos k x).ne'

private lemma gridWindow_le_one (k : ℕ) (j : Fin (k + 1)) (x : ℝ) : gridWindow k j x ≤ 1 := by
  have hs : gridWindow k j x ^ 2 ≤ 1 := by
    rw [← gridWindow_square_partition k x]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (gridWindow k i x)) (Finset.mem_univ j)
  nlinarith [div_nonneg (le_max_left 0 (1 - |(k : ℝ) * clampUnit x - j.val|)) (Real.sqrt_nonneg (gridTentEnergy k x))]

private lemma gridTent_active_card (k : ℕ) (x : ℝ) : (Finset.univ.filter fun j : Fin (k + 1) => gridTent k j x ≠ 0).card ≤ 2 := by
  let t := (k : ℝ) * clampUnit x
  let m := Nat.floor t
  have hsub : (Finset.univ.filter fun j : Fin (k + 1) => gridTent k j x ≠ 0).image Fin.val ⊆ {m, m + 1} := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hne : gridTent k j x ≠ 0 := (Finset.mem_filter.mp hj).2
    have hd : |t - j.val| < 1 := by by_contra h; exact hne (max_eq_left (by dsimp [t] at h; linarith))
    have hm : (m : ℝ) ≤ t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1)
    have hlt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hlow : m ≤ j.val := by
      by_contra h
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j.val + 1 ≤ m)
      linarith [(abs_lt.mp hd).2]
    have hhigh : j.val ≤ m + 1 := by
      by_contra h
      have : (m : ℝ) + 2 ≤ j.val := by exact_mod_cast (by omega : m + 2 ≤ j.val)
      linarith [(abs_lt.mp hd).1]
    rcases (by omega : j.val = m ∨ j.val = m + 1) with h | h <;> simp [h]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  exact hcard.trans (by simp)

private lemma gridTent_modulus (k : ℕ) (j : Fin (k + 1)) (x y : ℝ) :
    |gridTent k j x - gridTent k j y| ≤ (k : ℝ) * |x - y| := by
  have hcl : |clampUnit x - clampUnit y| ≤ |x - y| := by
    have h1 : |clampUnit x - clampUnit y| ≤ |max 0 x - max 0 y| := by
      simpa [clampUnit, max_eq_right (abs_nonneg (max 0 x - max 0 y))] using
        abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
    have h2 : |max 0 x - max 0 y| ≤ |x - y| := by
      simpa [max_eq_right (abs_nonneg (x - y))] using abs_max_sub_max_le_max (0 : ℝ) x 0 y
    exact h1.trans h2
  have h1 : |gridTent k j x - gridTent k j y| ≤ abs (|(k : ℝ) * clampUnit x - j.val| - |(k : ℝ) * clampUnit y - j.val|) := by
    have h := abs_max_sub_max_le_max (0 : ℝ) (1 - |(k : ℝ) * clampUnit x - j.val|) 0 (1 - |(k : ℝ) * clampUnit y - j.val|)
    have hr : max 0 |(1 - |(k : ℝ) * clampUnit x - j.val|) - (1 - |(k : ℝ) * clampUnit y - j.val|)| =
        abs (|(k : ℝ) * clampUnit x - j.val| - |(k : ℝ) * clampUnit y - j.val|) := by
      rw [max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, abs_sub_comm]
    simpa only [gridTent, sub_self, abs_zero, hr] using h
  refine h1.trans ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left hcl (Nat.cast_nonneg k)

theorem gridTensorWindow_continuous (d k : ℕ) (j : Fin d → Fin (k + 1)) : Continuous (gridTensorWindow d k j) :=
  continuous_finsetProd _ fun i _ =>
    (((by unfold gridTent clampUnit; fun_prop : Continuous (gridTent k (j i))).div
      ((continuous_finsetSum _ fun l _ => (by unfold gridTent clampUnit; fun_prop : Continuous (gridTent k l)).pow 2).sqrt)
      fun x => (Real.sqrt_pos.mpr (gridTentEnergy_pos k x)).ne').comp (continuous_apply i))

theorem gridTensorWindow_nonneg (d k : ℕ) (j : Fin d → Fin (k + 1)) (x : Covariate d) :
    0 ≤ gridTensorWindow d k j x :=
  Finset.prod_nonneg fun i _ => div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)

theorem gridTensorWindow_le_one (d k : ℕ) (j : Fin d → Fin (k + 1)) (x : Covariate d) :
    gridTensorWindow d k j x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)) fun i _ => gridWindow_le_one k (j i) (x i)

theorem gridTensorWindow_square_partition (d k : ℕ) (x : Covariate d) :
    (∑ j : Fin d → Fin (k + 1), gridTensorWindow d k j x ^ 2) = 1 := by
  simp only [gridTensorWindow, ← Finset.prod_pow]
  rw [← Fintype.prod_sum fun i (j : Fin (k + 1)) => gridWindow k j (x i) ^ 2]
  simp [gridWindow_square_partition]

theorem gridPriorField_continuous (d k : ℕ) (η : ℝ) (ξ : (Fin d → Fin (k + 1)) → Fin 3) :
    Continuous (gridPriorField d k η ξ) :=
  (continuous_finsetSum _ fun j _ => (gridTensorWindow_continuous d k j).mul_const _).const_mul _

theorem ternaryValue_one_abs_le (y : Fin 3) : |ternaryValue 1 y| ≤ 1 := by fin_cases y <;> norm_num [ternaryValue]

private def gridTensorActive (d k : ℕ) (x : Covariate d) : Finset (Fin d → Fin (k + 1)) :=
  Fintype.piFinset fun i => Finset.univ.filter fun j : Fin (k + 1) => gridTent k j (x i) ≠ 0

private lemma gridTensorActive_card (d k : ℕ) (x : Covariate d) : (gridTensorActive d k x).card ≤ 2 ^ d := by
  rw [gridTensorActive, Fintype.card_piFinset]
  exact (Finset.prod_le_prod (g := fun _ => 2) fun i _ => gridTent_active_card k (x i)).trans_eq (by simp)

private lemma gridTensorWindow_eq_zero_of_not_active (d k : ℕ) (j : Fin d → Fin (k + 1))
    (x : Covariate d) (hj : j ∉ gridTensorActive d k x) : gridTensorWindow d k j x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, gridTent k (j i) (x i) = 0 := by simpa [gridTensorActive, Fintype.mem_piFinset] using hj
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gridWindow, hi])

theorem gridPriorField_abs_bound (d k : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (ξ : (Fin d → Fin (k + 1)) → Fin 3) (x : Covariate d) :
    |gridPriorField d k η ξ x| ≤ (2 : ℝ) ^ d * η := by
  rw [gridPriorField, abs_mul, abs_of_nonneg hη,
    ← Finset.sum_subset (Finset.subset_univ (gridTensorActive d k x)) fun j _ hj => by simp [gridTensorWindow_eq_zero_of_not_active d k j x hj]]
  have hsum : |∑ j ∈ gridTensorActive d k x, gridTensorWindow d k j x * ternaryValue 1 (ξ j)| ≤ (2 : ℝ) ^ d :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => by
      rw [abs_mul, abs_of_nonneg (gridTensorWindow_nonneg d k j x)]
      exact (mul_le_mul (gridTensorWindow_le_one d k j x) (ternaryValue_one_abs_le (ξ j)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast gridTensorActive_card d k x))
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum hη

theorem gridPriorField_holder_bound (d k : ℕ) (s b : ℝ) (hk : 1 ≤ k) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    (ξ : (Fin d → Fin (k + 1)) → Fin 3) (x y : Covariate d) :
    |gridPriorField d k (b / (k : ℝ) ^ s) ξ x - gridPriorField d k (b / (k : ℝ) ^ s) ξ y| ≤
      (68 * (2 : ℝ) ^ d * (d + 1)) * b * euclideanNorm (x - y) ^ s := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let η := b / (k : ℝ) ^ s
  have hη : 0 ≤ η := by positivity
  have hwinMod (j : Fin (k + 1)) (u v : ℝ) : |gridWindow k j u - gridWindow k j v| ≤ 34 * k * |u - v| := by
    let A := Real.sqrt (gridTentEnergy k u); let B := Real.sqrt (gridTentEnergy k v)
    have hA : (1 / 2 : ℝ) ≤ A := by nlinarith [Real.sqrt_nonneg (gridTentEnergy k u), Real.sq_sqrt (gridTentEnergy_pos k u).le, gridTentEnergy_lower k u]
    have hB : (1 / 2 : ℝ) ≤ B := by nlinarith [Real.sqrt_nonneg (gridTentEnergy k v), Real.sq_sqrt (gridTentEnergy_pos k v).le, gridTentEnergy_lower k v]
    have hEmod : |gridTentEnergy k u - gridTentEnergy k v| ≤ 8 * k * |u - v| := by
      let S := (Finset.univ.filter fun l : Fin (k + 1) => gridTent k l u ≠ 0) ∪
               (Finset.univ.filter fun l : Fin (k + 1) => gridTent k l v ≠ 0)
      have hcard : (S.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_union_le _ _).trans (by have := gridTent_active_card k u; have := gridTent_active_card k v; omega)
      change |(∑ l, gridTent k l u ^ 2) - (∑ l, gridTent k l v ^ 2)| ≤ _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
        have hu : gridTent k l u = 0 := by by_contra h; exact hl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hv : gridTent k l v = 0 := by by_contra h; exact hl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        simp [hu, hv]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 2 * (k : ℝ) * |u - v|) fun l _ => ?_).trans ?_)
      · rw [show gridTent k l u ^ 2 - gridTent k l v ^ 2 = (gridTent k l u - gridTent k l v) * (gridTent k l u + gridTent k l v) by ring,
          abs_mul, abs_of_nonneg (show 0 ≤ gridTent k l u + gridTent k l v from add_nonneg (le_max_left _ _) (le_max_left _ _))]
        nlinarith [gridTent_modulus k l u v, gridTent_le_one k l u, gridTent_le_one k l v,
          abs_nonneg (gridTent k l u - gridTent k l v),
          mul_nonneg (sub_nonneg.mpr (gridTent_modulus k l u v)) (add_nonneg (le_max_left 0 (1 - |(k : ℝ) * clampUnit u - l.val|)) (le_max_left 0 (1 - |(k : ℝ) * clampUnit v - l.val|)))]
      · simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (u - v))]
    have hroot : |B - A| ≤ 8 * k * |u - v| := by
      rw [abs_sub_comm]
      have hid : |gridTentEnergy k u - gridTentEnergy k v| = |A - B| * (A + B) := by
        conv_lhs => rw [← Real.sq_sqrt (gridTentEnergy_pos k u).le, ← Real.sq_sqrt (gridTentEnergy_pos k v).le]
        rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_of_nonneg (show 0 ≤ A + B by linarith)]
      rw [hid] at hEmod; nlinarith [abs_nonneg (A - B)]
    have hid : gridWindow k j u - gridWindow k j v = (gridTent k j u - gridTent k j v) / A + gridTent k j v * (B - A) / (A * B) := by
      change gridTent k j u / A - gridTent k j v / B = _; field_simp [show A ≠ 0 by linarith, show B ≠ 0 by linarith]; ring
    rw [hid]
    have h1 : |(gridTent k j u - gridTent k j v) / A| ≤ 2 * k * |u - v| := by
      rw [abs_div, abs_of_pos (show 0 < A by linarith)]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [gridTent_modulus k j u v, mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (u - v))])
    have h2 : |gridTent k j v * (B - A) / (A * B)| ≤ 32 * k * |u - v| := by
      rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ gridTent k j v from le_max_left _ _), abs_of_pos (by positivity : 0 < A * B)]
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hg0 : 0 ≤ gridTent k j v := le_max_left _ _
      have hAB : (1 / 4 : ℝ) ≤ A * B := by nlinarith
      have h1' : gridTent k j v * |B - A| ≤ 8 * k * |u - v| := by
        nlinarith [gridTent_le_one k j v, hg0, abs_nonneg (B - A), hroot,
          mul_nonneg (sub_nonneg.mpr (gridTent_le_one k j v)) (abs_nonneg (B - A))]
      have h2' : 8 * (k : ℝ) * |u - v| ≤ 32 * k * |u - v| * (A * B) := by
        have := mul_le_mul_of_nonneg_left hAB (show 0 ≤ 32 * (k : ℝ) * |u - v| by positivity)
        linarith
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hprodMod (s' : Finset (Fin d)) (f g : Fin d → ℝ) (hf : ∀ i ∈ s', |f i| ≤ 1) (hg : ∀ i ∈ s', |g i| ≤ 1) :
      |(∏ i ∈ s', f i) - (∏ i ∈ s', g i)| ≤ ∑ i ∈ s', |f i - g i| := by
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert i s' hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
        show f i * (∏ j ∈ s', f j) - g i * (∏ j ∈ s', g j) = (f i - g i) * (∏ j ∈ s', f j) + g i * ((∏ j ∈ s', f j) - (∏ j ∈ s', g j)) by ring]
      have hp : |∏ j ∈ s', f j| ≤ 1 := by rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => hf j (Finset.mem_insert_of_mem hj)
      refine (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (by nlinarith [abs_nonneg (f i - g i)])
          ((mul_le_mul (hg i (Finset.mem_insert_self ..)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => hg j (Finset.mem_insert_of_mem hj)))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have hlip : |gridPriorField d k η ξ x - gridPriorField d k η ξ y| ≤ (68 * (2 : ℝ) ^ d * (d + 1)) * η * k * euclideanNorm (x - y) := by
    let S := gridTensorActive d k x ∪ gridTensorActive d k y
    have hcard : (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
      have h : S.card ≤ 2 ^ d + 2 ^ d := (Finset.card_union_le ..).trans (Nat.add_le_add (gridTensorActive_card d k x) (gridTensorActive_card d k y))
      have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ d + (2 : ℝ) ^ d := by exact_mod_cast h
      linarith
    have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
    have hcoord (i : Fin d) : |(x - y) i| ≤ euclideanNorm (x - y) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ i))
    rw [gridPriorField, gridPriorField, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      simp [gridTensorWindow_eq_zero_of_not_active d k j x fun h => hj (Finset.mem_union_left _ h),
            gridTensorWindow_eq_zero_of_not_active d k j y fun h => hj (Finset.mem_union_right _ h)],
      abs_mul, abs_of_nonneg hη]
    have hsum : |∑ j ∈ S, (gridTensorWindow d k j x - gridTensorWindow d k j y) * ternaryValue 1 (ξ j)| ≤
        68 * (2 : ℝ) ^ d * (d + 1) * k * euclideanNorm (x - y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 34 * (k : ℝ) * d * euclideanNorm (x - y)) fun j _ => ?_).trans ?_)
      · rw [abs_mul]
        have htm : |gridTensorWindow d k j x - gridTensorWindow d k j y| ≤ 34 * k * d * euclideanNorm (x - y) :=
          (hprodMod Finset.univ (fun i => gridWindow k (j i) (x i)) (fun i => gridWindow k (j i) (y i))
            (fun i _ => by rw [abs_of_nonneg (show 0 ≤ gridWindow k (j i) (x i) from div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))]; exact gridWindow_le_one k (j i) (x i))
            (fun i _ => by rw [abs_of_nonneg (show 0 ≤ gridWindow k (j i) (y i) from div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))]; exact gridWindow_le_one k (j i) (y i))).trans
            ((Finset.sum_le_sum (g := fun _ => 34 * (k : ℝ) * euclideanNorm (x - y)) fun i _ =>
              (hwinMod (j i) (x i) (y i)).trans (mul_le_mul_of_nonneg_left (hcoord i) (by positivity))).trans_eq (by simp; ring))
        exact (mul_le_mul htm (ternaryValue_one_abs_le (ξ j)) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      · simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 34 * (k : ℝ) * d * euclideanNorm (x - y) by positivity),
          mul_nonneg (show 0 ≤ (2 : ℝ) ^ d * k by positivity) hn]
    exact (mul_le_mul_of_nonneg_left hsum hη).trans_eq (by ring)
  have hbdd : |gridPriorField d k η ξ x - gridPriorField d k η ξ y| ≤ (68 * (2 : ℝ) ^ d * (d + 1)) * η := by
    have hab : |gridPriorField d k η ξ x - gridPriorField d k η ξ y| ≤ |gridPriorField d k η ξ x| + |gridPriorField d k η ξ y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (gridPriorField d k η ξ x) 0 (gridPriorField d k η ξ y)
    nlinarith [gridPriorField_abs_bound d k η hη ξ x, gridPriorField_abs_bound d k η hη ξ y, mul_nonneg (show 0 ≤ (2 : ℝ) ^ d by positivity) hη]
  let A := 68 * (2 : ℝ) ^ d * (d + 1); let r := euclideanNorm (x - y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have heq : A * η * ((k : ℝ) * r) ^ s = A * b * r ^ s := by
    rw [Real.mul_rpow hkp.le hr]; dsimp [η]; field_simp [(Real.rpow_pos_of_pos hkp s).ne']
  by_cases hkr : (k : ℝ) * r ≤ 1
  · exact (hlip.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (mul_nonneg hkp.le hr) hkr hs1) (by positivity)).trans_eq heq)
  · have h1 : A * η ≤ A * η * ((k : ℝ) * r) ^ s := by
      nlinarith [Real.one_le_rpow (le_of_lt (lt_of_not_ge hkr)) hs, show 0 ≤ A * η by positivity]
    exact hbdd.trans (h1.trans_eq heq)

theorem gridPatch_measurable (d k : ℕ) (j : Fin d → Fin (k + 1)) : MeasurableSet (gridPatch d k j) := by
  rw [show gridPatch d k j = ⋂ i : Fin d, {x : Covariate d | |(k : ℝ) * clampUnit (x i) - (j i).val| ≤ 1} by ext x; simp [gridPatch]]
  exact MeasurableSet.iInter fun i => measurableSet_le (by unfold clampUnit; fun_prop : Continuous fun x : Covariate d => |(k : ℝ) * clampUnit (x i) - (j i).val|).measurable measurable_const

theorem gridTensorWindow_zero_outside_patch (d k : ℕ) (j : Fin d → Fin (k + 1))
    (x : Covariate d) (hx : x ∉ gridPatch d k j) : gridTensorWindow d k j x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gridWindow, show gridTent k (j i) (x i) = 0 from max_eq_left (by linarith [lt_of_not_ge hi])])

theorem gridPatch_cube_probability_bound (d k : ℕ) (j : Fin d → Fin (k + 1)) (hk : 0 < k) :
    (cubeVolume d).real (gridPatch d k j) ≤ (2 / (k : ℝ)) ^ d := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  let R : Set (Covariate d) := Set.univ.pi fun i => Icc (((j i).val - 1 : ℝ) / k) (((j i).val + 1 : ℝ) / k)
  have hsub : gridPatch d k j ∩ unitCube d ⊆ R := fun x hx => Set.mem_pi.mpr fun i _ => by
    have hi := hx.1 i; rw [show clampUnit (x i) = x i by simp [clampUnit, max_eq_right (hx.2 i).1, min_eq_right (hx.2 i).2]] at hi
    exact ⟨(div_le_iff₀ hkp).mpr (by linarith [(abs_le.mp hi).1]), (le_div_iff₀ hkp).mpr (by linarith [(abs_le.mp hi).2])⟩
  have hvol : volume R = ENNReal.ofReal ((2 / (k : ℝ)) ^ d) := by
    dsimp [R]; rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, show ∀ i : Fin d, (((j i).val + 1 : ℝ) / k) - (((j i).val - 1 : ℝ) / k) = 2 / k from fun _ => by ring,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) d).symm
  have hb : cubeVolume d (gridPatch d k j) ≤ ENNReal.ofReal ((2 / (k : ℝ)) ^ d) := by
    rw [cubeVolume, Measure.restrict_apply (gridPatch_measurable d k j), ← hvol]; exact measure_mono hsub
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem grid_observed_patch_degree (d k n : ℕ) (x : Fin n → Covariate d) (j : Fin d → Fin (k + 1)) :
    (Finset.univ.filter fun l : Fin d → Fin (k + 1) =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch d k j)
        (Finset.univ.filter fun i => x i ∈ gridPatch d k l)).card ≤ 5 ^ d := by
  let N : Finset (Fin d → Fin (k + 1)) := Fintype.piFinset fun r => Finset.univ.filter fun l : Fin (k + 1) => |((j r).val : ℝ) - l.val| ≤ 2
  have hsub : (Finset.univ.filter fun l : Fin d → Fin (k + 1) =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch d k j)
        (Finset.univ.filter fun i => x i ∈ gridPatch d k l)) ⊆ N := fun l hl => by
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hl).2
    refine Fintype.mem_piFinset.mpr fun r => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := abs_le.mp ((Finset.mem_filter.mp hi).2 r); have h2 := abs_le.mp ((Finset.mem_filter.mp hi').2 r)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [show N.card = ∏ r : Fin d, (Finset.univ.filter fun l : Fin (k + 1) => |((j r).val : ℝ) - l.val| ≤ 2).card from Fintype.card_piFinset _]
  refine (Finset.prod_le_prod (g := fun _ : Fin d => 5) fun r _ => ?_).trans_eq (by simp)
  have himg : (Finset.univ.filter fun l : Fin (k + 1) => |((j r).val : ℝ) - l.val| ≤ 2).image Fin.val ⊆ Finset.Icc ((j r).val - 2) ((j r).val + 2) := by
    intro v hv; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    have hd := abs_le.mp (Finset.mem_filter.mp hl).2
    have h1 : (j r).val ≤ l.val + 2 := by exact_mod_cast (by linarith : ((j r).val : ℝ) ≤ l.val + 2)
    have h2 : l.val ≤ (j r).val + 2 := by exact_mod_cast (by linarith : (l.val : ℝ) ≤ (j r).val + 2)
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have h := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h; omega

end NearlyMinimax
