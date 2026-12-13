module

public import NearlyMinimax.LowSmoothnessPrior
public import NearlyMinimax.ElementaryUpper

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace NearlyMinimax

section
/-! # Normalized tent windows for the order-zero lower bound

The manuscript uses smooth periodic compact bumps. For `0 < s ≤ 1` only
continuity and Hölder bounds are required. Normalized finite-grid tents,
extended by coordinate clamping, provide an alternative globally continuous
partition with local support on the design cube.
-/

attribute [local instance] Classical.propDecidable

section
variable {k : ℕ} (j : Fin (k + 1)) (x : ℝ)

def clampUnit : ℝ := min 1 (max 0 x)

theorem clampUnit_mem : clampUnit x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _

def gridTent : ℝ :=
  max 0 (1 - |(k : ℝ) * clampUnit x - j.val|)

theorem gridTent_nonneg : 0 ≤ gridTent j x :=
  le_max_left _ _

theorem gridTent_le_one : gridTent j x ≤ 1 := by
  unfold gridTent
  bound

theorem gridTent_continuous : Continuous (gridTent j) := by
  unfold gridTent clampUnit
  fun_prop

variable (k)

def gridTentEnergy : ℝ := ∑ j : Fin (k + 1), gridTent j x ^ 2

theorem gridTentEnergy_lower : (1 / 4 : ℝ) ≤ gridTentEnergy k x := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (k + 1), (1 / 2 : ℝ) ≤ gridTent j x := by
    let t := (k : ℝ) * clampUnit x
    have ht0 := mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1
    have htk : t ≤ k := by
      simpa [t] using mul_le_mul_of_nonneg_left (clampUnit_mem x).2 (Nat.cast_nonneg k)
    let j := Nat.floor (t + 1 / 2)
    have hfloor : (j : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
    have hlt : t + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjk : j ≤ k := by
      by_contra h
      have hj : (k : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : k + 1 ≤ j)
      linarith
    refine ⟨⟨j, by omega⟩, ?_⟩
    have hdist : |t - j| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans (by linarith)
      (le_max_right _ _)
  have hsq : (1 / 4 : ℝ) ≤ gridTent j x ^ 2 := by nlinarith
  exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg (gridTent i x)) (Finset.mem_univ j))

theorem gridTentEnergy_pos : 0 < gridTentEnergy k x :=
  lt_of_lt_of_le (by norm_num) (gridTentEnergy_lower k x)

variable {k}

def gridWindow : ℝ :=
  gridTent j x / Real.sqrt (gridTentEnergy k x)

variable {x j}

theorem gridWindow_nonneg : 0 ≤ gridWindow j x :=
  div_nonneg (gridTent_nonneg j x) (Real.sqrt_nonneg _)

theorem gridWindow_continuous : Continuous (gridWindow j) := (gridTent_continuous j).div (show Continuous (gridTentEnergy k) from continuous_finsetSum _ (fun j _ => (gridTent_continuous j).pow 2)).sqrt
    (fun x => ne_of_gt (Real.sqrt_pos.mpr (gridTentEnergy_pos k x)))

/-- The normalized windows form an exact squared partition of unity. -/
theorem gridWindow_square_partition :
    (∑ j : Fin (k + 1), gridWindow j x ^ 2) = 1 := by
  simp only [gridWindow, div_pow, Real.sq_sqrt (gridTentEnergy_pos k x).le]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (gridTentEnergy_pos k x))

theorem gridWindow_le_one : gridWindow j x ≤ 1 := by
  have hs : gridWindow j x ^ 2 ≤ 1 := by
    rw [← gridWindow_square_partition]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (gridWindow i x)) (Finset.mem_univ j)
  nlinarith

end

section
variable {d k : ℕ} (j : Fin d → Fin (k + 1)) (x : Covariate d)

def gridTensorWindow : ℝ :=
  ∏ i, gridWindow (j i) (x i)

theorem gridTensorWindow_continuous :
    Continuous (gridTensorWindow j) :=
  continuous_finsetProd _ (fun i _ => (gridWindow_continuous).comp (continuous_apply i))

variable {j}

theorem gridTensorWindow_nonneg :
    0 ≤ gridTensorWindow j x := Finset.prod_nonneg (fun i _ => gridWindow_nonneg)

theorem gridTensorWindow_le_one :
    gridTensorWindow j x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => gridWindow_nonneg)
    (fun i _ => gridWindow_le_one)

variable (k)

def gridTentActive (x : ℝ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => gridTent j x ≠ 0)

/-- At most two one-dimensional tents are nonzero at any point. -/
theorem gridTent_active_card (x : ℝ) : (gridTentActive k x).card ≤ 2 := by
  have hsub : (gridTentActive k x).image Fin.val ⊆
      {Nat.floor ((k : ℝ) * clampUnit x), Nat.floor ((k : ℝ) * clampUnit x) + 1} := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have gridTent_active_indices :
        i.val = Nat.floor ((k : ℝ) * clampUnit x) ∨
          i.val = Nat.floor ((k : ℝ) * clampUnit x) + 1 := by
      let t := (k : ℝ) * clampUnit x
      let m := Nat.floor t
      have hd : |t - i.val| < 1 := by
        by_contra h
        exact (Finset.mem_filter.mp hi).2 (max_eq_left (by dsimp [t] at h; linarith))
      have hm := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (clampUnit_mem x).1)
      have hlt := Nat.lt_floor_add_one t
      have hlow : m ≤ i.val := by
        by_contra h
        have hcast : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : i.val + 1 ≤ m)
        linarith [(abs_lt.mp hd).2]
      have hhigh : i.val ≤ m + 1 := by
        by_contra h
        have hcast : (m : ℝ) + 2 ≤ i.val := by exact_mod_cast (by omega : m + 2 ≤ i.val)
        linarith [(abs_lt.mp hd).1]
      grind
    rcases gridTent_active_indices with h | h <;> simp [h]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  grind

theorem gridWindow_eq_zero_iff (j : Fin (k + 1)) (x : ℝ) :
    gridWindow j x = 0 ↔ gridTent j x = 0 := by
  simp only [gridWindow, div_eq_zero_iff, ne_of_gt (Real.sqrt_pos.mpr (gridTentEnergy_pos k x)),
    or_false]

def gridTensorActive : Finset (Fin d → Fin (k + 1)) :=
  Fintype.piFinset (fun i => gridTentActive k (x i))

theorem gridTensorWindow_eq_zero_of_not_active
    (hj : j ∉ gridTensorActive k x) : gridTensorWindow j x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (by
      simpa [gridTensorActive, Fintype.mem_piFinset] using hj)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply (gridWindow_eq_zero_iff k (j i) (x i)).mpr
  simpa [gridTentActive] using hi

theorem gridTensor_active_card : (gridTensorActive k x).card ≤ 2 ^ d := by
  rw [gridTensorActive, Fintype.card_piFinset]
  apply LE.le.trans_eq (Finset.prod_le_prod (fun i _ => gridTent_active_card k (x i)))
  simp

end

section
variable (k : ℕ) (j : Fin (k + 1)) (x y : ℝ)

theorem gridTent_modulus :
    |gridTent j x - gridTent j y| ≤ (k : ℝ) * |x - y| := by
  have hmax : |gridTent j x - gridTent j y| ≤
      abs (|(k : ℝ) * clampUnit x - j.val| - |(k : ℝ) * clampUnit y - j.val|) := by
    have hr : max 0 |(1 - |(k : ℝ) * clampUnit x - j.val|) -
        (1 - |(k : ℝ) * clampUnit y - j.val|)| =
        abs (|(k : ℝ) * clampUnit x - j.val| - |(k : ℝ) * clampUnit y - j.val|) := by
      grind
    simpa only [gridTent, sub_self, abs_zero, hr] using abs_max_sub_max_le_max (0 : ℝ)
        (1 - |(k : ℝ) * clampUnit x - j.val|) 0 (1 - |(k : ℝ) * clampUnit y - j.val|)
  have clampUnit_modulus : |clampUnit x - clampUnit y| ≤ |x - y| := by
    have hmax : |max 0 x - max 0 y| ≤ |x - y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
        abs_max_sub_max_le_max (0 : ℝ) x 0 y
    have hmin : |clampUnit x - clampUnit y| ≤ |max 0 x - max 0 y| := by
      simpa only [clampUnit, sub_self, abs_zero,
        max_eq_right (abs_nonneg (max 0 x - max 0 y))] using
        abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
    order
  apply le_trans hmax
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left clampUnit_modulus (Nat.cast_nonneg k)

/-- The normalization energy has a scale-correct uniform Lipschitz bound. -/
theorem gridTentEnergy_modulus :
    |gridTentEnergy k x - gridTentEnergy k y| ≤ 8 * k * |x - y| := by
  let S := gridTentActive k x ∪ gridTentActive k y
  have hcard : S.card ≤ 4 := (Finset.card_union_le _ _).trans
    (by have hx := gridTent_active_card k x; have hy := gridTent_active_card k y; omega)
  have hzero (j : Fin (k + 1)) (hj : j ∉ S) :
      gridTent j x ^ 2 - gridTent j y ^ 2 = 0 := by
    have hx : gridTent j x = 0 := by
      simpa [gridTentActive] using fun h => hj (Finset.mem_union_left _ h)
    have hy : gridTent j y = 0 := by
      simpa [gridTentActive] using fun h => hj (Finset.mem_union_right _ h)
    simp [*]
  have hpoint (j : Fin (k + 1)) :
      |gridTent j x ^ 2 - gridTent j y ^ 2| ≤ 2 * k * |x - y| := by
    have hx0 := gridTent_nonneg j x
    have hy0 := gridTent_nonneg j y
    have hx1 := gridTent_le_one j x
    have hy1 := gridTent_le_one j y
    rw [show gridTent j x ^ 2 - gridTent j y ^ 2 =
      (gridTent j x - gridTent j y) * (gridTent j x + gridTent j y) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
    nlinarith [gridTent_modulus k j x y, abs_nonneg (gridTent j x - gridTent j y),
      mul_nonneg (sub_nonneg.mpr (gridTent_modulus k j x y)) (add_nonneg hx0 hy0)]
  change |(∑ j, gridTent j x ^ 2) - (∑ j, gridTent j y ^ 2)| ≤ _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S)
    (fun j _ hj => hzero j hj)]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun j _ => hpoint j))
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcast : (S.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  nlinarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (x - y))]

theorem gridTentEnergy_sqrt_lower :
    (1 / 2 : ℝ) ≤ Real.sqrt (gridTentEnergy k x) := by
  nlinarith [Real.sqrt_nonneg (gridTentEnergy k x),
    Real.sq_sqrt (gridTentEnergy_pos k x).le, gridTentEnergy_lower k x]

theorem gridTentEnergy_sqrt_modulus :
    |Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y)| ≤ 8 * k * |x - y| := by
  have hx := gridTentEnergy_sqrt_lower k x
  have hy := gridTentEnergy_sqrt_lower k y
  have hid : |gridTentEnergy k x - gridTentEnergy k y| =
      |Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y)| *
        (Real.sqrt (gridTentEnergy k x) + Real.sqrt (gridTentEnergy k y)) := by
    conv_lhs => rw [← Real.sq_sqrt (gridTentEnergy_pos k x).le, ← Real.sq_sqrt (gridTentEnergy_pos k y).le]
    rw [show Real.sqrt (gridTentEnergy k x) ^ 2 - Real.sqrt (gridTentEnergy k y) ^ 2 =
      (Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y)) *
        (Real.sqrt (gridTentEnergy k x) + Real.sqrt (gridTentEnergy k y)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (gridTentEnergy k x))
        (Real.sqrt_nonneg (gridTentEnergy k y)))]
  have hb := gridTentEnergy_modulus k x y
  rw [hid] at hb
  nlinarith [abs_nonneg (Real.sqrt (gridTentEnergy k x) - Real.sqrt (gridTentEnergy k y))]

theorem gridWindow_modulus :
    |gridWindow j x - gridWindow j y| ≤ 34 * k * |x - y| := by
  let A := Real.sqrt (gridTentEnergy k x)
  let B := Real.sqrt (gridTentEnergy k y)
  have hA := gridTentEnergy_sqrt_lower k x
  have hB := gridTentEnergy_sqrt_lower k y
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hAB : (1 / 4 : ℝ) ≤ A * B := by nlinarith
  have hroot : |B - A| ≤ 8 * k * |x - y| := by
    simpa only [abs_sub_comm] using gridTentEnergy_sqrt_modulus k x y
  have hfirst : |(gridTent j x - gridTent j y) / A| ≤ 2 * k * |x - y| := by
    rw [abs_div, abs_of_pos hAp]
    apply (div_le_iff₀ hAp).mpr
    have htent := gridTent_modulus k j x y
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (x - y))]
  have hsecond : |gridTent j y * (B - A) / (A * B)| ≤ 32 * k * |x - y| := by
    rw [abs_div, abs_mul, abs_of_nonneg (gridTent_nonneg j y), abs_of_pos (mul_pos hAp hBp)]
    apply (div_le_iff₀ (mul_pos hAp hBp)).mpr
    have htent := gridTent_le_one j y
    have hnonneg := gridTent_nonneg j y
    have habs := abs_nonneg (B - A)
    nlinarith
  have hid : gridWindow j x - gridWindow j y =
      (gridTent j x - gridTent j y) / A + gridTent j y * (B - A) / (A * B) := by
    change gridTent j x / A - gridTent j y / B = _
    grind
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

end

private theorem bounded_product_modulus {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hh := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hgi := hg i (Finset.mem_insert_self _ _)
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    exact add_le_add (by bound)
      (by simpa only [one_mul] using mul_le_mul hgi hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))

variable {d k : ℕ} (η : ℝ) (hη : 0 ≤ η) (ξ : (Fin d → Fin (k + 1)) → Fin 3)
  (j : Fin d → Fin (k + 1)) (x y : Covariate d)

theorem gridTensorWindow_modulus :
    |gridTensorWindow j x - gridTensorWindow j y| ≤
      34 * k * d * euclideanNorm (x - y) := by
  have hh := bounded_product_modulus (Finset.univ : Finset (Fin d))
    (f := fun i => gridWindow (j i) (x i))
    (fun i _ => by rw [abs_of_nonneg (gridWindow_nonneg)]; exact gridWindow_le_one)
    (fun i _ => by rw [abs_of_nonneg (gridWindow_nonneg (j := j i))]; exact gridWindow_le_one (x := y i))
  apply le_trans hh
  calc
    _ ≤ ∑ _i : Fin d, 34 * (k : ℝ) * euclideanNorm (x - y) := by
      apply Finset.sum_le_sum
      intro i _
      let x' := x - y
      have coordinate_abs_le_euclideanNorm : |x' i| ≤ euclideanNorm x' := by
        have hs :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x' j)) (Finset.mem_univ i)
        have he : euclideanNorm x' ^ 2 = ∑ j, x' j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg
          (fun j _ => sq_nonneg _))
        have hn : 0 ≤ euclideanNorm x' := Real.sqrt_nonneg _
        nlinarith [sq_abs (x' i), abs_nonneg (x' i)]
      exact (gridWindow_modulus k (j i) (x i) (y i)).trans
        (mul_le_mul_of_nonneg_left coordinate_abs_le_euclideanNorm (by positivity))
    _ = _ := by simp; ring

def gridPriorField : ℝ :=
  η * ∑ j, gridTensorWindow j x * ternaryValue 1 (ξ j)

theorem ternaryValue_one_abs_le {y : Fin 3} : |ternaryValue 1 y| ≤ 1 := by
  fin_cases y <;> norm_num [ternaryValue]

include hη

theorem gridPriorField_abs_bound :
    |gridPriorField η ξ x| ≤ (2 : ℝ) ^ d * η := by
  have heq : (∑ j, gridTensorWindow j x * ternaryValue 1 (ξ j)) =
      ∑ j ∈ gridTensorActive k x, gridTensorWindow j x * ternaryValue 1 (ξ j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [gridTensorWindow_eq_zero_of_not_active k x hj]
  rw [gridPriorField, abs_mul, abs_of_nonneg hη, heq]
  have hsum : |∑ j ∈ gridTensorActive k x,
      gridTensorWindow j x * ternaryValue 1 (ξ j)| ≤ (2 : ℝ) ^ d := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _j ∈ gridTensorActive k x, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (gridTensorWindow_nonneg x)]
        simpa only [one_mul] using mul_le_mul (gridTensorWindow_le_one x)
          (ternaryValue_one_abs_le) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast gridTensor_active_card k x
  nlinarith

variable {x}

theorem gridPriorField_lipschitz_bound :
    |gridPriorField η ξ x - gridPriorField η ξ y| ≤
      (68 * (2 : ℝ) ^ d * (d + 1)) * η * k * euclideanNorm (x - y) := by
  let S := gridTensorActive k x ∪ gridTensorActive k y
  have hcard : (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
    have h := (Finset.card_union_le (gridTensorActive k x) (gridTensorActive k y)).trans
      (Nat.add_le_add (gridTensor_active_card k x) (gridTensor_active_card k y))
    simpa only [S, two_mul] using by exact_mod_cast h
  have hn : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have hpoint (j : Fin d → Fin (k + 1)) :
      |(gridTensorWindow j x - gridTensorWindow j y) * ternaryValue 1 (ξ j)| ≤
        34 * k * d * euclideanNorm (x - y) := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul (gridTensorWindow_modulus j x y)
      (ternaryValue_one_abs_le) (abs_nonneg _) (by positivity :
        0 ≤ 34 * (k : ℝ) * d * euclideanNorm (x - y))
  have hsum : |∑ j ∈ S, (gridTensorWindow j x - gridTensorWindow j y) *
      ternaryValue 1 (ξ j)| ≤ 68 * (2 : ℝ) ^ d * (d + 1) * k * euclideanNorm (x - y) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum (fun j _ => hpoint j))
    simp
    have h := mul_le_mul_of_nonneg_right hcard
      (by positivity : 0 ≤ 34 * (k : ℝ) * d * euclideanNorm (x - y))
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d * k) hn]
  rw [gridPriorField, gridPriorField, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
    have hx := gridTensorWindow_eq_zero_of_not_active k x
      (fun h => hj (Finset.mem_union_left _ h))
    have hy := gridTensorWindow_eq_zero_of_not_active k y
      (fun h => hj (Finset.mem_union_right _ h))
    simp [hx, hy]),
    abs_mul, abs_of_nonneg hη]
  nlinarith

omit hη

/-- Interpolation of a uniform oscillation bound and a scale `k` Lipschitz bound. -/
theorem scaled_lipschitz_holder_bound (s b k A r u : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b) (hk : 0 < k) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hbounded : u ≤ A * (b / k ^ s)) (hlip : u ≤ A * (b / k ^ s) * k * r) :
    u ≤ A * b * r ^ s := by
  have hkp := Real.rpow_pos_of_pos hk s
  have hcoef : 0 ≤ A * (b / k ^ s) := by positivity
  have heq : A * (b / k ^ s) * (k * r) ^ s = A * b * r ^ s := by
    rw [Real.mul_rpow hk.le hr]
    field_simp
  by_cases hkr : k * r ≤ 1
  · have hsmall := Real.self_le_rpow_of_le_one (mul_nonneg hk.le hr) hkr hs1
    nlinarith
  · have hlarge := Real.one_le_rpow (le_of_lt (lt_of_not_ge hkr)) hs
    nlinarith

theorem gridPriorField_holder_bound {s b : ℝ} (hk : 1 ≤ k)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : 0 ≤ b)
    {ξ : (Fin d → Fin (k + 1)) → Fin 3} {x y : Covariate d} :
    |gridPriorField (b / (k : ℝ) ^ s) ξ x - gridPriorField (b / (k : ℝ) ^ s) ξ y| ≤
      (68 * (2 : ℝ) ^ d * (d + 1)) * b * euclideanNorm (x - y) ^ s := by
  have hη : 0 ≤ b / (k : ℝ) ^ s := by positivity
  apply scaled_lipschitz_holder_bound s b k (68 * (2 : ℝ) ^ d * (d + 1)) _ _ hs hs1 hb
    (by positivity) (by positivity) (Real.sqrt_nonneg _)
  · have hx := gridPriorField_abs_bound _ hη ξ x
    have hy := gridPriorField_abs_bound _ hη ξ y
    have hab : |gridPriorField (b / (k : ℝ) ^ s) ξ x -
        gridPriorField (b / (k : ℝ) ^ s) ξ y| ≤
          |gridPriorField (b / (k : ℝ) ^ s) ξ x| + |gridPriorField (b / (k : ℝ) ^ s) ξ y| :=
      by
        grind
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d) hη]
  · exact gridPriorField_lipschitz_bound _ hη ξ y

/-- A support patch, defined globally through the same clamp as its window. -/
def gridPatch : Set (Covariate d) :=
  {x | ∀ i, |(k : ℝ) * clampUnit (x i) - (j i).val| ≤ 1}

theorem gridPatch_measurable :
    MeasurableSet (gridPatch j) := by
  have heq : gridPatch j = ⋂ i : Fin d, {x : Covariate d |
      |(k : ℝ) * clampUnit (x i) - (j i).val| ≤ 1} := by
    ext x
    simp [gridPatch]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_le
  · have hc : Continuous (fun x : Covariate d => |(k : ℝ) * clampUnit (x i) - (j i).val|) := by
      unfold clampUnit
      fun_prop
    exact hc.measurable
  fun_prop

theorem gridTensorWindow_zero_outside_patch
    (hx : x ∉ gridPatch j) : gridTensorWindow j x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((gridWindow_eq_zero_iff k (j i) (x i)).mpr
    (max_eq_left (by linarith)))

/-- Actual uniform-design patch probability has the required volume scaling. -/
theorem gridPatch_cube_probability_bound (hk : 0 < k) :
    (cubeVolume d).real (gridPatch j) ≤ (2 / (k : ℝ)) ^ d := by
  have hkp : 0 < (k : ℝ) := by positivity
  let R := Set.univ.pi
    (fun i => Icc (((j i).val - 1 : ℝ) / k) (((j i).val + 1 : ℝ) / k))
  have hsub : gridPatch j ∩ unitCube d ⊆ R := by
    intro x hx
    rw [Set.mem_pi]
    intro i _
    have hi := hx.1 i
    rw [(show clampUnit (x i) = (x i) by
      have hx := hx.2 i
      simp [clampUnit, max_eq_right hx.1, min_eq_right hx.2])] at hi
    constructor
    · apply (div_le_iff₀ hkp).mpr
      grind
    · apply (le_div_iff₀ hkp).mpr
      grind
  have hvol : volume R = ENNReal.ofReal ((2 / (k : ℝ)) ^ d) := by
    dsimp [R]
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc]
    have hwidth (i : Fin d) : (((j i).val + 1 : ℝ) / k) - (((j i).val - 1 : ℝ) / k) = 2 / k := by ring
    simp_rw [hwidth]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkp.le) d).symm
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  rw [cubeVolume, Measure.restrict_apply (gridPatch_measurable j), ← hvol]
  exact measure_mono hsub

def gridNeighbors (j : Fin (k + 1)) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun l => |(j.val : ℝ) - l.val| ≤ 2)

theorem gridNeighbors_card {j : Fin (k + 1)} : (gridNeighbors j).card ≤ 5 := by
  have hsub : (gridNeighbors j).image Fin.val ⊆ Finset.Icc (j.val - 2) (j.val + 2) := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    have hdist := (Finset.mem_filter.mp hi).2
    have hl1 : j.val ≤ i.val + 2 := by exact_mod_cast (by linarith [(abs_le.mp hdist).2] :
      (j.val : ℝ) ≤ i.val + 2)
    have hl2 : i.val ≤ j.val + 2 := by exact_mod_cast (by linarith [(abs_le.mp hdist).1] :
      (i.val : ℝ) ≤ j.val + 2)
    simp [*]
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h
  omega

def gridTensorNeighbors : Finset (Fin d → Fin (k + 1)) :=
  Fintype.piFinset (fun i => gridNeighbors (j i))

/-- Every actual observation-support graph has uniformly bounded closed degree. -/
theorem grid_observed_patch_degree {n : ℕ} {x : Fin n → Covariate d}
    {j : Fin d → Fin (k + 1)} :
    (Finset.univ.filter fun l : Fin d → Fin (k + 1) =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch j)
        (Finset.univ.filter fun i => x i ∈ gridPatch l)).card ≤ 5 ^ d := by
  have hsub : (Finset.univ.filter fun l : Fin d → Fin (k + 1) =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch j)
        (Finset.univ.filter fun i => x i ∈ gridPatch l)) ⊆ gridTensorNeighbors j := by
    intro l hl
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hl).2
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hj' := abs_le.mp ((Finset.mem_filter.mp hi).2 i)
    have hl' := abs_le.mp ((Finset.mem_filter.mp hi').2 i)
    grind
  exact (Finset.card_le_card hsub).trans (by
      rw [gridTensorNeighbors, Fintype.card_piFinset]
      apply LE.le.trans_eq (Finset.prod_le_prod (fun i _ => gridNeighbors_card))
      simp)
end

section
/-! Exact restriction of actual patch scores to their observed support.
The resulting estimates depend on the actual patch count, while regression
values and weights may depend arbitrarily on the observed design tuple. -/

attribute [local instance] Classical.propDecidable

section
variable {n : ℕ} {a V η z : ℝ} {g w : Fin n → ℝ} {y : Fin n → Fin 3} {i : Fin n}
  (hp : ∀ k, 0 < ternaryMass a (g k + η * w k * z) V (y k))
include hp

private theorem patch_variance_ratio' :
    patchVarianceTerm a V η g w y z i / patchResponseProduct a V η g w y z =
      ternaryVarianceDerivative a (y i) / ternaryMass a (g i + η * w i * z) V (y i) := by
  unfold patchVarianceTerm patchResponseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_div_mul_right _ _ (ne_of_gt (Finset.prod_pos (fun k _ => hp k)))

theorem patch_score_ratio_formula :
    patchObservableScore a V η g w y z =
      symmetricDifference (patchResponseProduct a V η g w y) /
        patchResponseProduct a V η g w y z -
      η ^ 2 * ∑ i, (w i) ^ 2 *
        (ternaryVarianceDerivative a (y i) / ternaryMass a (g i + η * w i * z) V (y i)) := by
  unfold patchObservableScore patchScoreNumerator
  rw [sub_div]
  simp_rw [mul_div_assoc, Finset.sum_div, mul_div_assoc, patch_variance_ratio' hp]

end

section
variable {n k : ℕ} {a V η z : ℝ} {g w : Fin n → ℝ} {S : Finset (Fin n)} {e : Fin k ≃ S}
  (hw : ∀ i, i ∉ S → w i = 0) {y : Fin n → Fin 3}
include hw

/-- Exact restriction to the patch, under any enumeration of its observation indices. -/
theorem patch_score_restrict
    (hp : ∀ i, 0 < ternaryMass a (g i + η * w i * z) V (y i)) :
    patchObservableScore a V η g w y z =
      patchObservableScore a V η (fun i => g (e i)) (fun i => w (e i))
        (fun i => y (e i)) z := by
  let O := ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ternaryMass a (g i) V (y i)
  have hO : O ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    grind
  have hfactor (u : ℝ) : patchResponseProduct a V η g w y u =
      O * patchResponseProduct a V η (fun i => g (e i)) (fun i => w (e i))
        (fun i => y (e i)) u := by
    unfold patchResponseProduct
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · apply Finset.prod_congr rfl
      grind
    · rw [Finset.prod_subtype S (fun _ => Iff.rfl)]
      exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  rw [patch_score_ratio_formula hp,
    patch_score_ratio_formula (fun i => hp (e i))]
  congr 1
  · unfold symmetricDifference
    grind
  · congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    grind

end

section
variable {n : ℕ} {a V η z ρ c : ℝ} {g w : Fin n → ℝ} {S : Finset (Fin n)}
  (y : Fin n → Fin 3) (hcount : 1 ≤ S.card) (ha : 0 < a) (hρ : 0 ≤ ρ) (hc : 0 < c)
  (hz : z ∈ Icc (-1 : ℝ) 1) (hwzero : ∀ i, i ∉ S → w i = 0) (hw : ∀ i ∈ S, |w i| ≤ 1)
  (hreg : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i ∈ S, |g i + η * w i * u| ≤ ρ)
include hcount ha hρ hc hz hwzero hw hreg

omit hcount

/-- Genuine full conditional response energy has the collision envelope,
with the actual support count rather than an assumed restricted experiment. -/
theorem patch_expected_score_energy_support_bound
    (hq : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i ∈ S, ∀ y,
      0 ≤ ternaryMass a (g i + η * w i * u) V y ∧
        ternaryMass a (g i + η * w i * u) V y ≤ 1)
    (hlower : ∀ i ∈ S, ∀ y, c ≤ ternaryMass a (g i + η * w i * z) V y)
    (hp : ∀ i y, 0 < ternaryMass a (g i + η * w i * z) V y) :
    patchExpectedScoreEnergy a V η g w z ≤
      if 2 ≤ S.card then ternaryScoreExponentialConstant a ρ c ^ S.card * η ^ 4 else 0 := by
  unfold patchExpectedScoreEnergy
  split_ifs with hcount
  · calc
      _ ≤ ∑ y : Fin n → Fin 3, patchResponseProduct a V η g w y z *
          (ternaryScoreExponentialConstant a ρ c ^ S.card * η ^ 4) := by
        apply Finset.sum_le_sum
        intro y _
        refine mul_le_mul_of_nonneg_left
          ?_
          (Finset.prod_nonneg (fun i _ => (hp i (y i)).le))
        have hq := fun u hu i hi => hq u hu i hi (y i)
        let e := S.equivFin.symm
        rw [patch_score_restrict hwzero (fun i => hp i (y i))]
        let M := (2 * ρ + a) / a ^ 2
        let K := M ^ 2 + 3 / a ^ 2
        have hs := patch_score_square_bound S.card V η (by omega) hz
          (by positivity) (by positivity) (by positivity) hc
          (fun i => hw (e i) (e i).property)
          (fun u hu i => (abs_of_nonneg (hq u hu (e i) (e i).property).1).trans_le
            (hq u hu (e i) (e i).property).2)
          (fun u hu i => ternary_mean_derivative_abs_bound ha hρ
            (hreg u hu (e i) (e i).property))
          (fun i => ternary_mean_second_derivative_abs_bound ha)
          (fun i => ternary_variance_derivative_abs_bound ha)
          (fun i => (fun i hi => hlower i hi (y i)) (e i) (e i).property)
        have hK : M ^ 2 + 2 / a ^ 2 + 1 / a ^ 2 = K := by grind
        rw [hK] at hs
        simpa [ternaryScoreExponentialConstant, K, M] using
          score_bound_exponential_absorption S.card (by omega) hc hs
      _ = _ := by rw [← Finset.sum_mul, patch_response_normalized a V η g w z ha.ne', one_mul]
  · have hlt : S.card < 2 := by omega
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    have patch_score_zero_of_support_count_lt_two :
        patchObservableScore a V η g w y z = 0 := by
      have hcases : S.card = 0 ∨ S.card = 1 := by omega
      rcases hcases with hzero | hone
      · have hnum := patch_score_cancel_zero a V η g w y z (fun i => hwzero i (by simp [Finset.card_eq_zero.mp hzero]))
        simp [patchObservableScore, hnum]
      · obtain ⟨i, hS⟩ := Finset.card_eq_one.mp hone
        simp [patchObservableScore, patch_score_cancel_singleton a V η g w y z ha.ne' i
            (fun k hki => hwzero k (by simp [*]))]
    rw [patch_score_zero_of_support_count_lt_two]
    ring

end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ}
  (A : Set α) (hA : MeasurableSet A) (a V η z : ℝ)

theorem patch_expected_score_energy_measurable
    {g w : α → Fin n → ℝ}
    (hg : ∀ i, Measurable (fun x => g x i)) (hw : ∀ i, Measurable (fun x => w x i)) :
    Measurable (fun x => patchExpectedScoreEnergy a V η (g x) (w x) z) := by
  have hq (u : ℝ) (i : Fin n) (y : Fin 3) :
      Measurable (fun x => ternaryMass a (g x i + η * w x i * u) V y) := by
    apply ternaryMass_measurable_comp
    fun_prop
  have hprod (s : Finset (Fin n)) (u : ℝ) (y : Fin n → Fin 3) :
      Measurable (fun x => ∏ i ∈ s, ternaryMass a (g x i + η * w x i * u) V (y i)) :=
    Finset.measurable_prod _ (fun i _ => hq u i (y i))
  have hpatch (u : ℝ) (y : Fin n → Fin 3) :
      Measurable (fun x => patchResponseProduct a V η (g x) (w x) y u) := hprod _ u y
  have hvar (i : Fin n) (y : Fin n → Fin 3) :
      Measurable (fun x => patchVarianceTerm a V η (g x) (w x) y z i) :=
    (hprod (Finset.univ.erase i) z y).const_mul _
  have hscore (y : Fin n → Fin 3) :
      Measurable (fun x => patchObservableScore a V η (g x) (w x) y z) := by
    exact (((hpatch 1 y).const_mul (1 / 2) |>.add ((hpatch (-1) y).const_mul (1 / 2))
      |>.sub (hpatch 0 y)).sub ((Finset.measurable_sum _ (fun i _ => (hw i).pow_const 2 |>.mul (hvar i y))).const_mul (η ^ 2))).div (hpatch z y)
  exact Finset.measurable_sum _ (fun y _ => (hpatch z y).mul ((hscore y).pow_const 2))

include hA

/-- The actual full conditional response energy, integrated over a genuine
IID design, satisfies the collision bound even when all fields depend on
the complete observed design tuple. -/
theorem iid_design_full_patch_score_energy_bound {ρ c : ℝ} {g w : (Fin n → α) → Fin n → ℝ}
    (hg : ∀ i, Measurable (fun x => g x i)) (hwmeas : ∀ i, Measurable (fun x => w x i))
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hmean : n * μ.real A ≤ 1)
    (hwzero : ∀ x i, x i ∉ A → w x i = 0)
    (hw : ∀ x i, x i ∈ A → |w x i| ≤ 1)
    (hreg : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i, x i ∈ A → |g x i + η * w x i * u| ≤ ρ)
    (hq : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i, x i ∈ A → ∀ y,
      0 ≤ ternaryMass a (g x i + η * w x i * u) V y ∧
        ternaryMass a (g x i + η * w x i * u) V y ≤ 1)
    (hlower : ∀ x i, x i ∈ A → ∀ y, c ≤ ternaryMass a (g x i + η * w x i * z) V y)
    (hp : ∀ x i y, 0 < ternaryMass a (g x i + η * w x i * z) V y) :
    (∫ x : Fin n → α, patchExpectedScoreEnergy a V η (g x) (w x) z
      ∂Measure.pi (fun _ : Fin n => μ)) ≤
      ternaryScoreExponentialConstant a ρ c ^ 2 * Real.exp (ternaryScoreExponentialConstant a ρ c) *
        η ^ 4 * (n * μ.real A) ^ 2 := by
  let K := ternaryScoreExponentialConstant a ρ c
  let e := fun k => if 2 ≤ k then K ^ k * η ^ 4 else 0
  have hK : 0 ≤ K := by dsimp [K, ternaryScoreExponentialConstant]; positivity
  have hpoint (x : Fin n → α) : patchExpectedScoreEnergy a V η (g x) (w x) z ≤
      e (designPatchCount n A x) := by
    let S := Finset.univ.filter (fun i : Fin n => x i ∈ A)
    have hS (i : Fin n) : i ∈ S ↔ x i ∈ A := by simp [S]
    exact patch_expected_score_energy_support_bound ha hρ hc hz
      (fun i hi => hwzero x i (fun h => hi ((hS i).mpr h)))
      (fun i hi => hw x i ((hS i).mp hi))
      (fun u hu i hi => hreg x u hu i ((hS i).mp hi))
      (fun u hu i hi y => hq x u hu i ((hS i).mp hi) y)
      (fun i hi y => hlower x i ((hS i).mp hi) y) (hp x)
  have he :
      Integrable (fun x : Fin n → α => e (designPatchCount n A x))
        (Measure.pi (fun _ : Fin n => μ)) := by
    apply Integrable.of_bound
      ((measurable_of_countable e).comp (design_patch_count_measurable hA)).aestronglyMeasurable
      (∑ k ∈ Finset.range (n + 1), |e k|)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg (e k))
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (design_patch_count_le A x)))
  refine (integral_mono ?_ he hpoint).trans
    (by
      rw [iid_design_count_integral hA]
      exact binomial_collision_energy_bound (μ.real A) K η measureReal_nonneg
        measureReal_le_one hK hmean (by rfl) (by rfl) (fun k hk => by grind))
  apply he.mono' (patch_expected_score_energy_measurable a V η z hg hwmeas).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact hpoint x
  · exact Finset.sum_nonneg (fun y _ => mul_nonneg
      (Finset.prod_nonneg (fun i _ => (hp x i (y i)).le)) (sq_nonneg _))

omit hA

/-- Uniform legal fields make their actual conditional response energies
integrable; no energy or integrability conclusion is assumed. -/
theorem patch_expected_score_energy_integrable
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ} {a V η z ρ c : ℝ} {g w : α → Fin n → ℝ}
    (hg : ∀ i, Measurable (fun x => g x i)) (hwmeas : ∀ i, Measurable (fun x => w x i))
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hw : ∀ x i, |w x i| ≤ 1)
    (hreg : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i, |g x i + η * w x i * u| ≤ ρ)
    (hq : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, ∀ i y,
      0 ≤ ternaryMass a (g x i + η * w x i * u) V y ∧
        ternaryMass a (g x i + η * w x i * u) V y ≤ 1)
    (hlower : ∀ x i y, c ≤ ternaryMass a (g x i + η * w x i * z) V y) :
    Integrable (fun x => patchExpectedScoreEnergy a V η (g x) (w x) z) μ := by
  cases n with
  | zero =>
    simp_rw [patch_expected_score_energy_zero]
    simp
  | succ n =>
    apply Integrable.of_bound
      (patch_expected_score_energy_measurable a V η z hg hwmeas).aestronglyMeasurable
      (ternaryScoreExponentialConstant a ρ c ^ (n + 1) * η ^ 4)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · let n := n + 1
      let g := g x
      let w := w x
      let M := (2 * ρ + a) / a ^ 2
      let K := M ^ 2 + 3 / a ^ 2
      unfold patchExpectedScoreEnergy
      calc
        _ ≤ ∑ y : Fin n → Fin 3,
            patchResponseProduct a V η g w y z * (ternaryScoreExponentialConstant a ρ c ^ n * η ^ 4) := by
          apply Finset.sum_le_sum
          intro y _
          refine mul_le_mul_of_nonneg_left ?_ (le_trans
            (pow_nonneg hc.le n) (patch_response_lower_bound n V η hc.le (fun i => (hlower x) i (y i))))
          have hs := patch_score_square_bound n V η (by omega) hz
            (by positivity) (by positivity) (by positivity) hc (hw x)
            (fun u hu i => (abs_of_nonneg ((hq x) u hu i (y i)).1).trans_le ((hq x) u hu i (y i)).2)
            (fun u hu i => ternary_mean_derivative_abs_bound ha hρ ((hreg x) u hu i))
            (fun i => ternary_mean_second_derivative_abs_bound ha)
            (fun i => ternary_variance_derivative_abs_bound ha) (fun i => (hlower x) i (y i))
          have hK : M ^ 2 + 2 / a ^ 2 + 1 / a ^ 2 = K := by grind
          rw [hK] at hs
          simpa [ternaryScoreExponentialConstant, K, M] using
            score_bound_exponential_absorption n (by omega) hc hs
        _ = _ := by rw [← Finset.sum_mul, patch_response_normalized a V η g w z (ne_of_gt ha), one_mul]
    · exact Finset.sum_nonneg (fun y _ => mul_nonneg
        (Finset.prod_nonneg (fun i _ => (hq x z hz i (y i)).1)) (sq_nonneg _))
end

section
/-! The actual grid prior's design-dependent conditional score energies. -/

attribute [local instance] Classical.propDecidable

def gridWindowCount (d k : ℕ) : ℕ := (k + 1) ^ d

section
variable (d k : ℕ) (η : ℝ) (hη : 0 ≤ η) (ξ : Fin (gridWindowCount d k) → Fin 3)
  (x : Covariate d) (j : Fin (gridWindowCount d k))

def gridWindowIndexEquiv : Fin (gridWindowCount d k) ≃ (Fin d → Fin (k + 1)) :=
  (Fintype.equivFinOfCardEq (by simp [gridWindowCount])).symm

variable {d k}

def indexedGridWindow : Covariate d → ℝ :=
  gridTensorWindow (gridWindowIndexEquiv d k j)

def indexedGridPatch : Set (Covariate d) :=
  gridPatch (gridWindowIndexEquiv d k j)

def indexedGridField : ℝ := η * ∑ j, indexedGridWindow j x * ternaryValue 1 (ξ j)

theorem indexedGridField_eq :
    indexedGridField η ξ =
      gridPriorField η (fun j => ξ ((gridWindowIndexEquiv d k).symm j)) := by
  funext x
  unfold indexedGridField gridPriorField
  congr 1
  exact Fintype.sum_equiv (gridWindowIndexEquiv d k) _ _ (fun j => by simp [indexedGridWindow])

theorem indexedGridField_continuous :
    Continuous (indexedGridField η ξ) := by
  rw [indexedGridField_eq]
  exact (continuous_finsetSum _ (fun j _ => (gridTensorWindow_continuous j).mul_const _)).const_mul _

include hη

variable {η}

theorem indexedGridField_abs_bound :
    |indexedGridField η ξ x| ≤ (2 : ℝ) ^ d * η := by
  rw [indexedGridField_eq]
  exact gridPriorField_abs_bound _ hη _ x

end

section
variable {d k n : ℕ} (η : ℝ) (x : Fin n → Covariate d)

variable (k)

def gridSampleWeights :
    Fin n → Fin (gridWindowCount d k) → ℝ := fun i j => indexedGridWindow j (x i)

theorem grid_latent_regression_eq
    (ξ : Fin (gridWindowCount d k) → Fin 3) (i : Fin n) :
    latentRegression η (fun _ => 0) (gridSampleWeights k x) ξ i =
      indexedGridField η ξ (x i) := by
  simp [latentRegression, indexedGridField, gridSampleWeights]

theorem grid_sample_squared_partition (i : Fin n) :
    (∑ j, gridSampleWeights k x i j ^ 2) = 1 := by
  exact (Fintype.sum_equiv (gridWindowIndexEquiv d k)
    (fun j => indexedGridWindow j (x i) ^ 2) (fun j => gridTensorWindow j (x i) ^ 2)
    (fun _ => rfl)).trans (by
      let x := x i
      simp only [gridTensorWindow, ← Finset.prod_pow]
      rw [← Fintype.prod_sum (fun i (j : Fin (k + 1)) => gridWindow j (x i) ^ 2)]
      simp [gridWindow_square_partition])

end

section
variable {d k n : ℕ} (a V η u : ℝ) (hη : 0 ≤ η) (x : Fin n → Covariate d)
  (ξ : Fin (gridWindowCount d k) → Fin 3) (j : Fin (gridWindowCount d k)) (i : Fin n)
include hη in
theorem grid_modified_regression_abs_bound
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    |latentRegressionWithout η (fun _ => 0) (gridSampleWeights k x) ξ j i +
      η * gridSampleWeights k x i j * u| ≤ ((2 : ℝ) ^ d + 2) * η := by
  let z := ternaryValue 1 (ξ j)
  have hz := @ternaryValue_one_abs_le (ξ j)
  have hw : |gridSampleWeights k x i j| ≤ 1 := by
    change |gridTensorWindow (gridWindowIndexEquiv d k j) (x i)| ≤ 1
    rw [abs_of_nonneg (gridTensorWindow_nonneg (x i))]
    exact gridTensorWindow_le_one _
  have hdiff : |u - z| ≤ 2 := by
    grind
  have heq : latentRegressionWithout η (fun _ => 0)
      (gridSampleWeights k x) ξ j i + η * gridSampleWeights k x i j * u =
        indexedGridField η ξ (x i) + η * gridSampleWeights k x i j * (u - z) := by
    rw [← grid_latent_regression_eq, latent_regression_decomposition]
    dsimp [z]
    ring
  rw [heq]
  have hterm : |η * gridSampleWeights k x i j * (u - z)| ≤ 2 * η := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hw hη) hdiff (abs_nonneg _) (by positivity : 0 ≤ η * 1)
    linarith
  exact (abs_add_le _ _).trans (by nlinarith [indexedGridField_abs_bound hη ξ (x i)])

variable (n)

def gridCoordinateEnergy
    (x : Fin n → Covariate d) : ℝ :=
  patchExpectedScoreEnergy a V η
    (latentRegressionWithout η (fun _ => 0)
      (gridSampleWeights k x) ξ j)
    (fun i => gridSampleWeights k x i j) (ternaryValue 1 (ξ j))

theorem grid_sample_weight_measurable :
    Measurable (fun x : Fin n → Covariate d => gridSampleWeights k x i j) :=
  ((gridTensorWindow_continuous (gridWindowIndexEquiv d k j)).comp
    (continuous_apply i)).measurable

theorem grid_excluded_field_measurable :
    Measurable (fun x : Fin n → Covariate d =>
      latentRegressionWithout η (fun _ => 0) (gridSampleWeights k x) ξ j i) := by
  unfold latentRegressionWithout
  exact measurable_const.add ((Finset.measurable_sum _
    (fun l _ => (grid_sample_weight_measurable n l i).mul_const _)).const_mul _)

def gridFullScoreEnergy
    (x : Fin n → Covariate d) : ℝ :=
  ∑ y, finiteResponseLikelihood a V
    (latentRegression η (fun _ => 0) (gridSampleWeights k x)) ξ y *
    (finiteExperimentScore a V η
      (latentRegression η (fun _ => 0) (gridSampleWeights k x)) ξ y) ^ 2

theorem indexed_grid_observed_patch_degree :
    (Finset.univ.filter fun l : Fin (gridWindowCount d k) =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ indexedGridPatch j)
        (Finset.univ.filter fun i => x i ∈ indexedGridPatch l)).card ≤ 5 ^ d := by
  have heq := Finset.card_equiv (gridWindowIndexEquiv d k) (s := Finset.univ.filter fun l =>
    ¬Disjoint (Finset.univ.filter fun i => x i ∈ indexedGridPatch j)
      (Finset.univ.filter fun i => x i ∈ indexedGridPatch l))
    (t := Finset.univ.filter fun l =>
      ¬Disjoint (Finset.univ.filter fun i => x i ∈ gridPatch (gridWindowIndexEquiv d k j))
        (Finset.univ.filter fun i => x i ∈ gridPatch l))
    (fun _ => by
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl)
  rw [heq]
  exact grid_observed_patch_degree

theorem grid_full_score_conditional_energy_bound
    (x : Fin n → Covariate d)
    (ha : a ≠ 0) (hp : ∀ i y, 0 < ternaryMass a (indexedGridField η ξ (x i)) V y) :
    gridFullScoreEnergy n a V η ξ x ≤ (5 : ℝ) ^ d *
      ∑ j, gridCoordinateEnergy n a V η ξ j x := by
  let f := latentRegression η (fun _ => 0) (gridSampleWeights k x)
  have h := latent_full_score_variance_bound (fun _ => 0)
    (gridSampleWeights k x) (fun j => Finset.univ.filter (fun i => x i ∈ indexedGridPatch j))
    (fun j i hi => gridTensorWindow_zero_outside_patch _ (by
      intro hmem
      apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩))
    (grid_sample_squared_partition k x)
    (indexed_grid_observed_patch_degree n x) ha (by
        intro i y
        simpa [f, grid_latent_regression_eq] using hp i y)
  simp_rw [ternary_index_product_integral] at h
  change gridFullScoreEnergy n a V η ξ x ≤ (5 ^ d : ℕ) *
    ∑ j, ∑ y, finiteResponseLikelihood a V f ξ y *
      (finiteCoordinateScore a V η f (gridSampleWeights k x) ξ y j) ^ 2 at h
  have hcoord (j : Fin (gridWindowCount d k)) :
      (∑ y, finiteResponseLikelihood a V f ξ y *
        (finiteCoordinateScore a V η f (gridSampleWeights k x) ξ y j) ^ 2) =
        gridCoordinateEnergy n a V η ξ j x := by
    unfold gridCoordinateEnergy patchExpectedScoreEnergy
    apply Finset.sum_congr rfl
    intro y _
    rw [latent_coordinate_score_eq_patch]
    congr 1
    simp only [finiteResponseLikelihood, patchResponseProduct, f]
    simp_rw [latent_regression_decomposition η (fun _ => 0)
      (gridSampleWeights k x) ξ j]
  grind

theorem grid_full_score_energy_measurable :
    Measurable (gridFullScoreEnergy n a V η ξ) := by
  let f :=
    fun x => latentRegression (m := gridWindowCount d k) η (fun _ => 0) (@gridSampleWeights d k n x)
  have hq (ξ' : Fin (gridWindowCount d k) → Fin 3) (i : Fin n) (y : Fin 3) :
      Measurable (fun x => ternaryMass a (f x ξ' i) V y) := by
    apply ternaryMass_measurable_comp
    simpa only [f, grid_latent_regression_eq, Function.comp_def] using
      ((indexedGridField_continuous η ξ').comp (continuous_apply i)).measurable
  have hL (ξ' : Fin (gridWindowCount d k) → Fin 3) (y : Fin n → Fin 3) :
      Measurable (fun x => finiteResponseLikelihood a V (f x) ξ' y) :=
    Finset.measurable_prod _ (fun i _ => hq ξ' i (y i))
  have hR (y : Fin n → Fin 3) :
      Measurable (fun x => finiteExperimentScore a V η (f x) ξ y) :=
    ((Finset.measurable_sum _ (fun j _ => (((hL (Function.update ξ j 2) y).const_mul (1 / 2)).add
        ((hL (Function.update ξ j 0) y).const_mul (1 / 2))).sub (hL (Function.update ξ j 1) y))).sub
      ((Finset.measurable_sum _ (fun i _ => (Finset.measurable_prod _ (fun l _ => hq ξ l (y l))).const_mul _)).const_mul (η ^ 2))).div (hL ξ y)
  exact Finset.measurable_sum _ (fun y _ => (hL ξ y).mul ((hR y).pow_const 2))

end

section
variable {d : ℕ} (C : ModelConstants d) (P : LowSmoothnessTernaryConstants C) (k n : ℕ)
  (η t : ℝ) (ξ : Fin (gridWindowCount d k) → Fin 3) (hk : 0 < k) (x : Fin n → Covariate d)
  (j : Fin (gridWindowCount d k)) (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1)
  (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ) (hvariance : η ^ 2 ≤ P.ρ)
include hη ht hfield hvariance

theorem grid_coordinate_energy_integrable :
    Integrable (gridCoordinateEnergy n P.a (P.variancePath η t) η ξ j)
      (Measure.pi (fun _ : Fin n => cubeVolume d)) := by
  let _ := cubeVolume_isProbability d
  let g := fun x =>
    @latentRegressionWithout (gridWindowCount d k) n η (fun _ => 0) (@gridSampleWeights d k n x) ξ j
  let w := fun x i => @gridSampleWeights d k n x i j
  let z := ternaryValue 1 (ξ j)
  have hz := abs_le.mp (@ternaryValue_one_abs_le (ξ j))
  have hreg (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) :=
    (grid_modified_regression_abs_bound η u hη x ξ j i hu).trans hfield
  have hlegal (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) :=
    P.path_legality η t (g x i + η * w x i * u) ht hvariance (hreg x u hu i)
  have hp (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) (y : Fin 3) :=
    P.c_pos.trans_le ((hlegal x u hu i).2.2.1 y)
  exact patch_expected_score_energy_integrable (V := P.variancePath η t)
    (grid_excluded_field_measurable n η ξ j) (grid_sample_weight_measurable n j)
    P.a_pos P.ρ_pos.le P.c_pos hz
    (fun x i => by
      change |gridTensorWindow (gridWindowIndexEquiv d k j) (x i)| ≤ 1
      rw [abs_of_nonneg (gridTensorWindow_nonneg _)]; exact gridTensorWindow_le_one _)
    hreg (fun x u hu i y => ⟨(hp x u hu i y).le,
      ternary_mass_le_one P.a_pos.ne' (fun b => (hp x u hu i b).le)⟩)
    (fun x i y => (hlegal x z hz i).2.2.1 y)

theorem grid_response_positive :
    ∀ i y, 0 < ternaryMass P.a (indexedGridField η ξ (x i)) (P.variancePath η t) y := by
  intro i y
  exact P.c_pos.trans_le ((P.path_legality η t _ ht hvariance
    ((indexedGridField_abs_bound hη ξ (x i)).trans (by nlinarith))).2.2.1 y)

theorem grid_full_score_energy_integrable :
    Integrable (gridFullScoreEnergy n P.a (P.variancePath η t) η ξ)
      (Measure.pi (fun _ : Fin n => cubeVolume d)) := by
  apply ((integrable_finsetSum (Finset.univ : Finset (Fin (gridWindowCount d k))) (fun j _ =>
    grid_coordinate_energy_integrable C P k n η t ξ j hη ht hfield hvariance)).const_mul ((5 : ℝ) ^ d)).mono' (grid_full_score_energy_measurable n P.a (P.variancePath η t) η ξ).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hp := grid_response_positive C P k n η t ξ x hη ht hfield hvariance
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact grid_full_score_conditional_energy_bound n P.a (P.variancePath η t) η ξ x P.a_pos.ne' hp
  · exact Finset.sum_nonneg (fun y _ => mul_nonneg
      (Finset.prod_nonneg (fun i _ => by simpa [grid_latent_regression_eq] using (hp i (y i)).le))
      (sq_nonneg _))

include hk

theorem grid_full_score_design_energy_bound
    (hmean : n * (2 / (k : ℝ)) ^ d ≤ 1) :
    (∫ x : Fin n → Covariate d, @gridFullScoreEnergy d k n P.a (P.variancePath η t) η ξ x
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)) ≤
      (5 : ℝ) ^ d * gridWindowCount d k *
        (ternaryScoreExponentialConstant P.a P.ρ P.c ^ 2 *
          Real.exp (ternaryScoreExponentialConstant P.a P.ρ P.c) * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2) := by
  let μ := Measure.pi (fun _ : Fin n => cubeVolume d)
  have hcoords (j : Fin (gridWindowCount d k)) :=
    grid_coordinate_energy_integrable C P k n η t ξ j hη ht hfield hvariance
  apply le_trans (integral_mono (grid_full_score_energy_integrable C P k n η t ξ hη ht hfield hvariance)
    ((integrable_finsetSum _ (fun j _ => hcoords j)).const_mul _)
    (fun x => @grid_full_score_conditional_energy_bound d k n P.a (P.variancePath η t) η ξ x
      P.a_pos.ne' (grid_response_positive C P k n η t ξ x hη ht hfield hvariance)))
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hcoords j)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (5 : ℝ) ^ d)
  calc
    _ ≤ ∑ _j : Fin (gridWindowCount d k),
        ternaryScoreExponentialConstant P.a P.ρ P.c ^ 2 *
          Real.exp (ternaryScoreExponentialConstant P.a P.ρ P.c) * η ^ 4 *
            (n * (2 / (k : ℝ)) ^ d) ^ 2 := Finset.sum_le_sum (fun j _ =>
      by
        let _ := cubeVolume_isProbability d
        let g := fun x =>
          @latentRegressionWithout (gridWindowCount d k) n η (fun _ => 0) (@gridSampleWeights d k n x) ξ j
        let w := fun x i => @gridSampleWeights d k n x i j
        let A := indexedGridPatch j
        let z := ternaryValue 1 (ξ j)
        have hz := abs_le.mp (@ternaryValue_one_abs_le (ξ j))
        have hreg (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) :=
          (grid_modified_regression_abs_bound η u hη x ξ j i hu).trans hfield
        have hlegal (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) :=
          P.path_legality η t (g x i + η * w x i * u) ht hvariance (hreg x u hu i)
        have hp (x : Fin n → Covariate d) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) (i : Fin n) (y : Fin 3) :=
          P.c_pos.trans_le ((hlegal x u hu i).2.2.1 y)
        have hvol : (cubeVolume d).real A ≤ (2 / (k : ℝ)) ^ d := gridPatch_cube_probability_bound _ hk
        have hmean' :=
          (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg n)).trans hmean
        have hbound := iid_design_full_patch_score_energy_bound A
          (gridPatch_measurable _) P.a (P.variancePath η t) η z
          (grid_excluded_field_measurable n η ξ j) (grid_sample_weight_measurable n j)
          P.a_pos P.ρ_pos.le P.c_pos hz hmean'
          (fun x i hi => gridTensorWindow_zero_outside_patch (gridWindowIndexEquiv d k j) hi)
          (fun x i _ => by
            change |gridTensorWindow (gridWindowIndexEquiv d k j) (x i)| ≤ 1
            rw [abs_of_nonneg (gridTensorWindow_nonneg _)]; exact gridTensorWindow_le_one _)
          (fun x u hu i _ => hreg x u hu i)
          (fun x u hu i _ y => ⟨(hp x u hu i y).le,
            ternary_mass_le_one P.a_pos.ne' (fun b => (hp x u hu i b).le)⟩)
          (fun x i _ y => (hlegal x z hz i).2.2.1 y) (fun x i y => hp x z hz i y)
        apply hbound.trans
        gcongr)
    _ = _ := by simp

/-- The actual latent-prior, design, and response score energy. -/
def gridPriorScoreEnergy (d k n : ℕ) (a v η t : ℝ) : ℝ :=
  ∑ ξ, activationProductPrior t ξ *
    ∫ x : Fin n → Covariate d, @gridFullScoreEnergy d k n a (v - η ^ 2 * t) η ξ x
      ∂Measure.pi (fun _ : Fin n => cubeVolume d)

omit hk hη ht hfield hvariance

/-- Uniform full score budget for the actual prior and the actual IID design.
Every energy bound is derived from the ternary likelihood, count law, and
window support geometry. -/
theorem grid_prior_score_energy_bound
    (hk : 1 ≤ k)
    (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ) (hvariance : η ^ 2 ≤ P.ρ)
    (hmean : n * (2 / (k : ℝ)) ^ d ≤ 1) :
    gridPriorScoreEnergy d k n P.a P.v η t ≤
      (40 : ℝ) ^ d * ternaryScoreExponentialConstant P.a P.ρ P.c ^ 2 *
        Real.exp (ternaryScoreExponentialConstant P.a P.ρ P.c) * n ^ 2 * η ^ 4 / (k : ℝ) ^ d := by
  let K := ternaryScoreExponentialConstant P.a P.ρ P.c
  let B := (5 : ℝ) ^ d * gridWindowCount d k *
    (K ^ 2 * Real.exp K * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2)
  have hkp : 0 < k := by omega
  have hbudget : gridPriorScoreEnergy d k n P.a P.v η t ≤ B := by
    unfold gridPriorScoreEnergy
    trans ∑ ξ, @activationProductPrior (gridWindowCount d k) t ξ * B
    · apply Finset.sum_le_sum
      intro ξ _
      exact mul_le_mul_of_nonneg_left
        (grid_full_score_design_energy_bound C P k n η t ξ hkp hη ht hfield hvariance hmean)
        (Finset.prod_nonneg (fun i _ => activation_prior_nonnegative t ht.1 ht.2 (ξ i)))
    rw [← Finset.sum_mul, activation_product_prior_normalized, one_mul]
  have hm : (gridWindowCount d k : ℝ) ≤ (2 * (k : ℝ)) ^ d := by
    simpa only [gridWindowCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k + 1) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k)) d
  apply le_trans hbudget
  calc
    _ ≤ (5 : ℝ) ^ d * (2 * (k : ℝ)) ^ d *
        (K ^ 2 * Real.exp K * η ^ 4 * (n * (2 / (k : ℝ)) ^ d) ^ 2) := by
      bound
    _ = _ := by
      rw [show (40 : ℝ) = 5 * 2 ^ 3 by norm_num]
      have htwo : ((2 : ℝ) ^ 3) ^ d = ((2 : ℝ) ^ d) ^ 3 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 d]
      simp only [mul_pow, div_pow, htwo]
      grind

end

/-- The actual model parameter in each latent state of the indexed grid prior. -/
def gridPathParameter {d : ℕ} {C : ModelConstants d} {P : LowSmoothnessTernaryConstants C}
    {k : ℕ} {η t : ℝ} (ξ : Fin (gridWindowCount d k) → Fin 3)
    (hη : 0 ≤ η) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfield : ((2 : ℝ) ^ d + 2) * η ≤ P.ρ) (hvariance : η ^ 2 ≤ P.ρ) :
    RegressionParameter d :=
  P.pathParameter (indexedGridField η ξ) (indexedGridField_continuous η ξ) η t ht hvariance
    (fun x => (indexedGridField_abs_bound hη ξ x).trans (by nlinarith))

end

/-! Fixed prior constants constructed from the strict original-model margins. -/

section
variable {d : ℕ} {C : ModelConstants d} (P : LowSmoothnessTernaryConstants C)

def lowSmoothnessScoreConstant : ℝ :=
  (40 : ℝ) ^ d * ternaryScoreExponentialConstant P.a P.ρ P.c ^ 2 *
    Real.exp (ternaryScoreExponentialConstant P.a P.ρ P.c)

theorem lowSmoothnessScoreConstant_nonneg : 0 ≤ lowSmoothnessScoreConstant P := by
  unfold lowSmoothnessScoreConstant
  positivity

end

structure LowSmoothnessPriorConstants {d : ℕ} (C : ModelConstants d) where
  ternary : LowSmoothnessTernaryConstants C
  b : ℝ
  b_pos : 0 < b
  b_le_one : b ≤ 1
  field_guard : ((2 : ℝ) ^ d + 2) * b ≤ ternary.ρ
  variance_guard : b ^ 2 ≤ ternary.ρ
  holder_guard : ((2 : ℝ) ^ d + 68 * (2 : ℝ) ^ d * (d + 1)) * b ≤ C.holderBound
  score_guard : lowSmoothnessScoreConstant ternary * b ^ 4 ≤ 1

/-- All prior legality and score guards hold for a fixed positive amplitude. -/
theorem lowSmoothnessPriorConstants_exists {d : ℕ} (C : ModelConstants d) :
    Nonempty (LowSmoothnessPriorConstants C) := by
  obtain ⟨P⟩ := lowSmoothnessTernaryConstants_exists C
  let M := (2 : ℝ) ^ d + 2
  let H := (2 : ℝ) ^ d + 68 * (2 : ℝ) ^ d * (d + 1)
  let Q := lowSmoothnessScoreConstant P
  have hM : 0 < M := by positivity
  have hH : 0 < H := by positivity
  have hQ := lowSmoothnessScoreConstant_nonneg P
  let b := min (min (min (min 1 (P.ρ / M)) (Real.sqrt P.ρ)) (C.holderBound / H)) (1 / (Q + 1))
  have hb : 0 < b := lt_min
    (lt_min (lt_min (lt_min (by norm_num) (div_pos P.ρ_pos hM)) (Real.sqrt_pos.mpr P.ρ_pos))
      (div_pos C.holderBound_pos hH)) (div_pos (by norm_num) (by linarith))
  have hbQ : b ≤ 1 / (Q + 1) := min_le_right _ _
  have hbH : b ≤ C.holderBound / H := (min_le_left _ _).trans (min_le_right _ _)
  have hbS : b ≤ Real.sqrt P.ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hbM : b ≤ P.ρ / M := (((min_le_left _ _).trans (min_le_left _ _)).trans
    (min_le_left _ _)).trans (min_le_right _ _)
  have hb1 : b ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans
    (min_le_left _ _)).trans (min_le_left _ _)
  have hvariance : b ^ 2 ≤ P.ρ := by
    nlinarith [Real.sq_sqrt P.ρ_pos.le, Real.sqrt_nonneg P.ρ]
  have hholder : H * b ≤ C.holderBound := by
    have h := (le_div_iff₀ hH).mp hbH
    nlinarith
  have hb4 : b ^ 4 ≤ b := by
    refine Eq.trans_le ?_ <| LE.le.trans_eq (mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 3) hb.le hb1) hb.le)
      (one_mul b)
    ring
  have hscore : Q * b ^ 4 ≤ 1 := by
    have h := (le_div_iff₀ (by linarith : 0 < Q + 1)).mp hbQ
    nlinarith
  refine ⟨⟨P, b, hb, hb1, ?_, hvariance, hholder, hscore⟩⟩
  have h := (le_div_iff₀ hM).mp hbM
  nlinarith

end NearlyMinimax
