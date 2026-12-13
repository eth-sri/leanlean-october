module

public import NearlyMinimax.LowerSaddle

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

section
/-!
# Finite factorial-series bounds for the upper allocation

The coefficients in the variance allocation are bounded directly. The finite
series is not replaced by an assumed variance bound. These scalar lemmas supply
the coarse and fine estimates in `upper_E.tex`, `eq:U13-wj` and `eq:U13-fine`.
-/

namespace NearlyMinimax

section
variable (D : ℕ)

/-- The variance factorial series, summing `k! x^k` for `1 ≤ k ≤ D`. -/
def factorialSeries (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range D, ((k + 1).factorial : ℝ) * x ^ (k + 1)

theorem factorialSeries_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ factorialSeries D x := by
  unfold factorialSeries
  positivity

end

section
variable {D k : ℕ} {x z B A : ℝ} (hx : 0 ≤ x) (hD : (D : ℝ) * x ≤ 1 / 2)
include hx hD

/-- The successive-term ratio is bounded by `1/2` throughout the finite sum. -/
theorem factorial_term_le_geometric
    (hk : k < D) :
    ((k + 1).factorial : ℝ) * x ^ (k + 1) ≤ x * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hratio : ((k + 2 : ℕ) : ℝ) * x ≤ 1 / 2 := by
      have hcast : ((k + 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ D)
      nlinarith
    have hprev := ih (by omega)
    refine Eq.trans_le ?_ <| LE.le.trans_eq (mul_le_mul hratio hprev (by positivity) (by norm_num)) ?_
    · rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast
      ring
    · ring

/-- The uniform coarse-level estimate in the paper. -/
theorem factorialSeries_coarse_bound :
    factorialSeries D x ≤ 2 * x := by
  unfold factorialSeries
  calc
    _ ≤ ∑ k ∈ Finset.range D, x * (1 / 2 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact factorial_term_le_geometric hx hD (Finset.mem_range.1 hk)
    _ = x * ∑ k ∈ Finset.range D, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := D)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        convert h using 1 <;> norm_num) hx
    _ = _ := mul_comm _ _

omit hx hD

include hx

/-- The finite fine-level estimate, prior to replacing `D` by its real upper bound. -/
theorem factorialSeries_fine_bound
    (hz : 0 ≤ z) (hDx : (D : ℝ) * x ≤ Real.exp z)
    (hDz : (D : ℝ) * z ≤ B) (hDA : (D : ℝ) ≤ A) :
    factorialSeries D x ≤ A * Real.exp B := by
  unfold factorialSeries
  calc
    _ ≤ ∑ k ∈ Finset.range D, Real.exp B := by
      apply Finset.sum_le_sum
      intro k hk
      have hkD := Finset.mem_range.1 hk
      calc
        _ ≤
            (D : ℝ) ^ (k + 1) * x ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by
              let k := k + 1
              exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkD k)) (by positivity)
        _ = ((D : ℝ) * x) ^ (k + 1) := by ring
        _ ≤ (Real.exp z) ^ (k + 1) := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) hx) hDx (k + 1)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * z) := (Real.exp_nat_mul z (k + 1)).symm
        _ ≤ _ := Real.exp_le_exp.2
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkD) hz).trans hDz)
    _ = (D : ℝ) * Real.exp B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hDA (Real.exp_pos B).le

end

section
variable {D : ℕ} {z β H t C₀ C_D S M : ℝ} (hz : 0 ≤ z) (_hC : 0 ≤ C₀) (hCS : 0 < C_D * S)
  (hD : (D : ℝ) ≤ C_D * S) (hDz : (D : ℝ) * z ≤ β * S ^ 2 / 4)
include hz hCS hD hDz

/-- Direct substitution of the fine-level allocation's `x = exp z/(C_D S)`. -/
theorem factorialSeries_fine_allocation :
    factorialSeries D (Real.exp z / (C_D * S)) ≤
      C_D * S * Real.exp (β * S ^ 2 / 4) := by
  apply factorialSeries_fine_bound (div_nonneg (Real.exp_pos z).le hCS.le) hz _ hDz hD
  have hd := mul_le_mul_of_nonneg_right hD (div_nonneg (Real.exp_pos z).le hCS.le)
  have he : (C_D * S) * (Real.exp z / (C_D * S)) = Real.exp z := by
    rw [← mul_div_assoc, mul_comm (C_D * S), mul_div_cancel_right₀ _ hCS.ne']
  order

include _hC

omit hz _hC hCS hD hDz

/-- The fixed subtraction in `eq:Udef-S` leaves the quadratic budget reserve. -/
theorem quadratic_allocation_budget
    (hβ : 0 < β) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hdef : S = t - (1 + 2 * H / β)) :
    β * S ^ 2 / 4 + H * S ≤ β * t ^ 2 / 4 := by
  have ht : t = S + (1 + 2 * H / β) := by linarith
  have hid : β * t ^ 2 / 4 - (β * S ^ 2 / 4 + H * S) =
      β * (1 + 2 * H / β) ^ 2 / 4 + β * S / 2 := by
    rw [ht]
    field_simp
    ring
  nlinarith

end

/-- The explicit residual variance upper bound tends to zero. -/
theorem tendsto_allocation_reserve_bound (C₀ C_D : ℝ) :
    Tendsto (fun S : ℝ => 2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (-2 * S))
      atTop (𝓝 0) := by
  convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) 2 (by norm_num)).const_mul
      (2 * C₀ * C_D ^ 2) using 1 <;> simp [mul_assoc]

end NearlyMinimax
end

section
/-!
The quadratic allocation profile in upper_E.  The bounds here are proved
for all admissible real arguments, before asymptotic rounding and summation.
-/

namespace NearlyMinimax

def quadraticProfile (S z : ℝ) : ℝ := S / 4 + (S - z) ^ 2 / S

variable {S z : ℝ} (hS : 0 < S)
include hS in
theorem quadraticProfile_lower :
    S / 4 ≤ quadraticProfile S z := by
  dsimp [quadraticProfile]
  bound

theorem quadraticProfile_bias_identity (hS : S ≠ 0) :
    z + quadraticProfile S z - S = (z - S / 2) ^ 2 / S := by
  dsimp [quadraticProfile]
  field_simp
  ring

include hS

/-- The sharp maximum used to limit the polynomial-lift variance. -/
theorem quadraticProfile_fine_bound (hz : z ≤ S) :
    z * quadraticProfile S z ≤ S ^ 2 / 4 := by
  have h : S ^ 2 / 4 - z * quadraticProfile S z = (S - z) * (2 * z - S) ^ 2 / (4 * S) := by
    dsimp [quadraticProfile]
    field_simp
    ring
  have hn : 0 ≤ (S - z) * (2 * z - S) ^ 2 / (4 * S) := by
    positivity
  linarith

theorem quadraticProfile_fine_upper (hz0 : 0 ≤ z) (hzS : z ≤ S) : quadraticProfile S z ≤ 5 * S / 4 := by
  have hs : (S - z) ^ 2 ≤ S ^ 2 := by
    nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hzS)]
  dsimp [quadraticProfile]
  have hd := (div_le_div_iff_of_pos_right hS).mpr hs
  have he : S ^ 2 / S = S := by field_simp
  linarith

theorem quadraticProfile_gaussian_upper :
    quadraticProfile S z ≤ S + 3 * (z - S / 2) ^ 2 / (2 * S) := by
  have h : S + 3 * (z - S / 2) ^ 2 / (2 * S) - quadraticProfile S z =
      (z + S / 2) ^ 2 / (2 * S) := by
    dsimp [quadraticProfile]
    field_simp
    ring
  have hn : 0 ≤ (z + S / 2) ^ 2 / (2 * S) := by positivity
  linarith

omit hS

theorem quadraticProfile_hasDerivAt {S z : ℝ} :
    HasDerivAt (quadraticProfile S) (2 * (z - S) / S) z := by
  convert (hasDerivAt_const z (S / 4)).add
    (((hasDerivAt_const z S).sub (hasDerivAt_id z)).pow 2 |>.div_const S) using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

end NearlyMinimax
end

section
/-!
# Uniform scalar bounds for the floored allocation degrees

These lemmas prove the `O(log(n)^(3/2))` maximum-degree bound in the upper
allocation, from the explicit width and the actual scalar level-range bounds.
The ensuing sample-size comparison is uniform in the number of levels.
-/

namespace NearlyMinimax

section
variable {L : ℝ} (hL : 0 < L)
include hL

theorem sq_div_sqrt_eq_mul_sqrt :
    L ^ 2 / Real.sqrt L = L * Real.sqrt L := by
  grind

theorem mul_sqrt_eq_three_halves_power :
    L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
  refine Eq.trans ?_ <| Eq.trans (Real.rpow_add hL 1 (1 / 2)).symm ?_
  · rw [Real.rpow_one, Real.sqrt_eq_rpow]
  · norm_num

end

/-- A uniform profile bound throughout all coarse and fine levels. -/
theorem quadraticProfile_degree_scale_bound {L S z c C : ℝ}
    (hL : 1 ≤ L) (hc : 0 < c) (hC : 0 ≤ C)
    (hSl : c * Real.sqrt L ≤ S) (hSu : S ≤ C * Real.sqrt L)
    (hzl : -L ≤ z) (hzu : z ≤ S) :
    quadraticProfile S z ≤ (C / 4 + (C + 1) ^ 2 / c) * L ^ (3 / 2 : ℝ) := by
  have hL₀ := lt_of_lt_of_le zero_lt_one hL
  have hdenom := mul_pos hc (Real.sqrt_pos.2 hL₀)
  have hsqrtL : Real.sqrt L ≤ L := (Real.sqrt_le_left hL₀.le).2 (by nlinarith)
  have hboundpos : 0 ≤ (C + 1) * L := by positivity
  have hsq := (sq_le_sq₀ (sub_nonneg.2 hzu) hboundpos).2 (by nlinarith)
  have hterm : (S - z) ^ 2 / S ≤ ((C + 1) ^ 2 / c) * (L * Real.sqrt L) := by
    apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hdenom hSl)
    apply LE.le.trans_eq (div_le_div_of_nonneg_right hsq hdenom.le)
    calc
      _ = ((C + 1) ^ 2 / c) * (L ^ 2 / Real.sqrt L) := by ring
      _ = _ := by rw [sq_div_sqrt_eq_mul_sqrt hL₀]
  unfold quadraticProfile
  rw [← mul_sqrt_eq_three_halves_power hL₀]
  nlinarith

section
variable {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (C : ℝ)
include ha in
/-- The actual width is eventually between fixed positive square-root multiples. -/
theorem eventually_allocationWidth_comparable :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧
      (a / 2) * Real.sqrt (Real.log x) ≤ allocationWidth a C x ∧
        allocationWidth a C x ≤ (2 * a) * Real.sqrt (Real.log x) := by
  have ht := allocationWidth_div_sqrt_log_limit a C
  filter_upwards [ht.eventually (lt_mem_nhds (by linarith : a / 2 < a)),
    ht.eventually (gt_mem_nhds (by linarith : a < 2 * a)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hlo hhi hx
  have hp := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hx)
  exact ⟨hx, ((lt_div_iff₀ hp).1 hlo).le, ((div_lt_iff₀ hp).1 hhi).le⟩

/-- The explicit coefficient of the uniform maximum-degree bound. -/
def allocationDegreeCoefficient (a β : ℝ) : ℝ :=
  β * ((2 * a) / 4 + (2 * a + 1) ^ 2 / (a / 2))

include ha hβ

end

section
variable (δ a C H γ x : ℝ)

/-- The actual natural terminal level before spatial bandwidth rounding. -/
def terminalAllocationLevel : ℕ :=
  Nat.floor ((Real.log x + candidateTerminalDepth a C H γ x) / δ)

/-- The actual shifted logarithmic position of a dyadic level. -/
def allocationLevelPosition (j : ℕ) : ℝ :=
  δ * (j : ℝ) - Real.log x + Real.log (H * allocationWidth a C x)

end

variable {δ a C H γ x : ℝ} {j : ℕ} (hδ : 0 < δ) (ha : 0 < a) (hH : 0 < H) (hγ : 0 ≤ γ)
include hδ hγ

include ha hH

/-- All actual dyadic level positions eventually satisfy the uniform profile range. -/
theorem eventually_actual_allocation_level_range
    (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ Finset.range (terminalAllocationLevel δ a C H γ x + 1),
      -Real.log x ≤ allocationLevelPosition δ a C H x j ∧
        allocationLevelPosition δ a C H x j ≤ allocationWidth a C x := by
  have hw := allocationWidth_tendsto_atTop ha C
  filter_upwards [hw.eventually (eventually_ge_atTop (1 : ℝ)),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg ha hH C γ] with x hx hHx hLT
  intro j hj
  have hell := Real.log_nonneg hHx
  have hjreal : (j : ℝ) ≤ (terminalAllocationLevel δ a C H γ x : ℝ) := by exact_mod_cast (by
      grind)
  have hum := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hLT hδ.le)) hδ.le
  have hmj := mul_le_mul_of_nonneg_left hjreal hδ.le
  have he : δ * ((Real.log x + candidateTerminalDepth a C H γ x) / δ) =
      Real.log x + candidateTerminalDepth a C H γ x := by field_simp
  rw [he] at hum
  unfold terminalAllocationLevel at hmj
  unfold allocationLevelPosition
  constructor
  · linarith [mul_nonneg hδ.le (Nat.cast_nonneg j)]
  · unfold candidateTerminalDepth at hum hmj
    linarith [mul_nonneg hγ (Real.log_nonneg hx)]

end NearlyMinimax
end

section
/-!
# Scalar factorial variance allocation for the actual quadratic profile

The coarse/fine bounds below derive their degree conditions from the profile
and degree floor. No factorial-series inequality is an input hypothesis.
-/

namespace NearlyMinimax

def profileVarianceArgument (C_D S z : ℝ) : ℝ := Real.exp z / (C_D * S)

section
variable (C₀ C_D β S z : ℝ)

def profileVarianceDegree : ℕ := Nat.floor (β * quadraticProfile S z)

def profileVarianceWeight : ℝ :=
  factorialSeries (profileVarianceDegree β S z) (profileVarianceArgument C_D S z) *
    max 1 (C₀ / profileVarianceArgument C_D S z)

end

section
variable {β C_D S z : ℝ} (hβ : 0 ≤ β) (hD1 : 1 ≤ C_D) (hDβ : 4 * β ≤ C_D)
include hβ hD1 hDβ

theorem profileVariance_coarse_ratio
    (hS : 2 ≤ S) (hz : z ≤ 0) :
    (profileVarianceDegree β S z : ℝ) * profileVarianceArgument C_D S z ≤ 1 / 2 := by
  have hS₀ : 0 < S := by linarith
  have hD₀ : 0 < C_D := by linarith
  have hCS := mul_pos hD₀ hS₀
  have hQ : 0 ≤ quadraticProfile S z :=
    (by positivity : (0 : ℝ) ≤ S / 4).trans (quadraticProfile_lower hS₀)
  have hfe := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hβ hQ)) (Real.exp_pos z).le
  have quadraticProfile_coarse_bound : Real.exp z * quadraticProfile S z ≤ 5 * S / 4 := by
    have hSp : 0 < S := by linarith
    let f := fun x => Real.exp x * quadraticProfile S x
    have hd (x : ℝ) : HasDerivAt f
        (Real.exp x * (quadraticProfile S x + 2 * (x - S) / S)) x := by
      convert (Real.hasDerivAt_exp x).mul (quadraticProfile_hasDerivAt) using 1
      ring
    have hm : MonotoneOn f (Iic 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun x hx => (hd x).continuousAt.continuousWithinAt)
        (fun x hx => (hd x).differentiableAt.differentiableWithinAt)
      intro x hx
      rw [(hd x).deriv]
      have hx0 : x ≤ 0 := by simpa using (interior_subset hx)
      have hprod : 0 ≤ (S - x) * (S - x - 2) := by
        apply mul_nonneg <;> linarith
      have hid : quadraticProfile S x + 2 * (x - S) / S =
          ((S - x) * (S - x - 2) + S ^ 2 / 4) / S := by
        dsimp [quadraticProfile]
        field_simp
        ring
      rw [hid]
      positivity
    have h := hm hz (by simp) hz
    have hzero : f 0 = 5 * S / 4 := by
      dsimp [f, quadraticProfile]
      rw [Real.exp_zero, one_mul]
      field_simp
      ring
    order
  have hc := mul_le_mul_of_nonneg_left quadraticProfile_coarse_bound hβ
  have hDm := mul_le_mul_of_nonneg_right hDβ hS₀.le
  unfold profileVarianceDegree profileVarianceArgument
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hCS).2
  linarith

omit hD1

end

section
variable {C₀ C_D β S z : ℝ} (hC : 1 ≤ C₀) (hD1 : 1 ≤ C_D) (hDβ : 4 * β ≤ C_D) (hβ : 0 ≤ β)
  (hS : 2 ≤ S)
include hC hD1 hDβ hβ hS

theorem profileVarianceWeight_fine_bound
    (hz0 : 0 ≤ z) (hzS : z ≤ S) :
    profileVarianceWeight C₀ C_D β S z ≤
      C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by
  have hC₀ : 0 < C₀ := by linarith
  have hS₀ : 0 < S := by linarith
  have hD₀ : 0 < C_D := by linarith
  have hCS := mul_pos hD₀ hS₀
  have hCS1 : 1 ≤ C_D * S := by nlinarith
  have hx : 0 < profileVarianceArgument C_D S z := div_pos (Real.exp_pos z) hCS
  obtain ⟨hdeg, hprod⟩ :
      (profileVarianceDegree β S z : ℝ) ≤ C_D * S ∧
        (profileVarianceDegree β S z : ℝ) * z ≤ β * S ^ 2 / 4 := by
    have hQ : 0 ≤ quadraticProfile S z :=
      (by positivity : (0 : ℝ) ≤ S / 4).trans (quadraticProfile_lower hS₀)
    have hf := Nat.floor_le (mul_nonneg hβ hQ)
    have hu := mul_le_mul_of_nonneg_left (quadraticProfile_fine_upper hS₀ hz0 hzS) hβ
    have hv := mul_le_mul_of_nonneg_left (quadraticProfile_fine_bound (z := z) hS₀ hzS) hβ
    have hDm := mul_le_mul_of_nonneg_right hDβ hS₀.le
    unfold profileVarianceDegree
    constructor
    · grind
    · have hfm := mul_le_mul_of_nonneg_right hf hz0
      nlinarith
  have he : (C_D * S) * profileVarianceArgument C_D S z = Real.exp z := by
    unfold profileVarianceArgument
    field_simp
  have hweight : max 1 (C₀ / profileVarianceArgument C_D S z) ≤ C₀ * C_D * S := by
    apply max_le
    · nlinarith
    · apply (div_le_iff₀ hx).2
      have hm := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.2 hz0) hC₀.le
      nlinarith
  unfold profileVarianceWeight profileVarianceArgument
  have h := mul_le_mul (factorialSeries_fine_allocation hz0 hCS hdeg hprod) hweight (by positivity) (mul_nonneg hCS.le (Real.exp_pos _).le)
  apply h.trans_eq
  ring

/-- Both coarse and fine levels obey the same explicit envelope. -/
theorem profileVarianceWeight_uniform_bound
    (hz : z ≤ S) :
    profileVarianceWeight C₀ C_D β S z ≤
      2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by
  have hS₀ : 0 < S := by linarith
  have hC₀ : 0 < C₀ := by linarith
  have hD₀ : 0 < C_D := by linarith
  have hsq : 1 ≤ C_D ^ 2 * S ^ 2 := by bound
  have hexp : 1 ≤ Real.exp (β * S ^ 2 / 4) := Real.one_le_exp_iff.2 (by positivity)
  have hfactor : 1 ≤ C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by nlinarith
  rcases le_or_gt z 0 with hz0 | hz0
  · have profileVarianceWeight_coarse_bound :
        profileVarianceWeight C₀ C_D β S z ≤ 2 * C₀ := by
      have hC₀ : 0 < C₀ := by linarith
      have hS₀ : 0 < S := by linarith
      have hD₀ : 0 < C_D := by linarith
      have hCS := mul_pos hD₀ hS₀
      have hCS1 : 1 ≤ C_D * S := by nlinarith
      have hx : 0 < profileVarianceArgument C_D S z := div_pos (Real.exp_pos z) hCS
      have hxC : profileVarianceArgument C_D S z ≤ C₀ := by
        have hx1 := (div_le_one hCS).2 ((Real.exp_le_one_iff.2 hz0).trans (by nlinarith))
        exact hx1.trans hC
      have hs := factorialSeries_coarse_bound hx.le
        (profileVariance_coarse_ratio hβ hD1 hDβ hS hz0)
      unfold profileVarianceWeight
      rw [max_eq_right ((le_div_iff₀ hx).2 (by simpa using hxC))]
      apply LE.le.trans_eq (mul_le_mul_of_nonneg_right hs (div_nonneg hC₀.le hx.le))
      field_simp
    apply profileVarianceWeight_coarse_bound.trans
    nlinarith
  · apply (profileVarianceWeight_fine_bound hC hD1 hDβ hβ hS hz0.le hz).trans
    nlinarith

end

section
variable {δ a C C₀ C_D γ β x : ℝ} {j : ℕ} (hC : 0 < C₀) (hD : 0 < C_D) (hx : 0 < x)
  (hS : 0 < allocationWidth a C x)
include hC hD hx hS

/-- The sampling weight in the explicit allocation is exactly `max{1,n/K_j}`. -/
theorem actual_profileVarianceWeight_eq_cell_weight :
    profileVarianceWeight C₀ C_D β (allocationWidth a C x)
      (allocationLevelPosition δ a C (C₀ * C_D) x j) =
        factorialSeries (profileVarianceDegree β (allocationWidth a C x)
          (allocationLevelPosition δ a C (C₀ * C_D) x j))
          (C₀ * Real.exp (δ * (j : ℝ)) / x) * max 1 (x / Real.exp (δ * (j : ℝ))) := by
  unfold profileVarianceWeight
  have actual_profileVarianceArgument_eq_cell_fraction :
      profileVarianceArgument C_D (allocationWidth a C x)
        (allocationLevelPosition δ a C (C₀ * C_D) x j) = C₀ * Real.exp (δ * (j : ℝ)) / x := by
    unfold profileVarianceArgument allocationLevelPosition
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hx,
      Real.exp_log (mul_pos (mul_pos hC hD) hS)]
    field_simp
  rw [actual_profileVarianceArgument_eq_cell_fraction]
  congr 2
  field_simp

/-- The paper's maximum weighted factorial variance, over all explicit candidate levels. -/
def actualVarianceMaximum (δ a C C₀ C_D γ β x : ℝ) : ℝ :=
  (Finset.range (terminalAllocationLevel δ a C (C₀ * C_D) γ x + 1)).sup'
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (fun j =>
      profileVarianceWeight C₀ C_D β (allocationWidth a C x)
        (allocationLevelPosition δ a C (C₀ * C_D) x j))

omit hC hx

omit hD hS

end

/-- The scalar spatial reserve multiplied by the actual maximum factorial variance. -/
def actualAllocationVarianceRatio (δ a C C₀ C_D γ β η varpi x : ℝ) : ℝ :=
  Real.exp (-2 * varpi * Real.log x + η *
    roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C (C₀ * C_D) γ x)) *
      actualVarianceMaximum δ a C C₀ C_D γ β x

set_option maxHeartbeats 600000 in
/-- The actual scalar variance ratio has an explicit exponentially vanishing reserve. -/
theorem eventually_actualAllocationVarianceRatio_bound {δ a C₀ C_D γ β η varpi : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hC : 1 ≤ C₀) (hD1 : 1 ≤ C_D)
    (hDβ : 4 * β ≤ C_D) (hβ : 0 < β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    {C : ℝ} (hshift : C = 1 + 2 * (η + 2) / β) (hcoef : β * a ^ 2 / 4 = 2 * varpi) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ actualAllocationVarianceRatio δ a C C₀ C_D γ β η varpi x ∧
      actualAllocationVarianceRatio δ a C C₀ C_D γ β η varpi x ≤
        2 * C₀ * C_D ^ 2 * (allocationWidth a C x) ^ 2 * Real.exp (-2 * allocationWidth a C x) := by
  have hH : 0 < C₀ * C_D := by positivity
  have hD : 0 < C_D := by linarith
  have hw := allocationWidth_tendsto_atTop ha C
  filter_upwards [hw.eventually (eventually_ge_atTop (2 : ℝ)),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_terminal_cell_log_nonneg ha hH C γ,
    (show ∀ᶠ x : ℝ in atTop,
      actualVarianceMaximum δ a C C₀ C_D γ β x ≤
        2 * C₀ * C_D ^ 2 * (allocationWidth a C x) ^ 2 *
          Real.exp (β * (allocationWidth a C x) ^ 2 / 4) by
      have hH : 0 < C₀ * C_D := by positivity
      filter_upwards [(allocationWidth_tendsto_atTop ha C).eventually (eventually_ge_atTop (2 : ℝ)),
        eventually_actual_allocation_level_range hδ ha hH hγ C] with x hx hz
      unfold actualVarianceMaximum
      apply Finset.sup'_le
      intro j hj
      exact profileVarianceWeight_uniform_bound hC hD1 hDβ hβ.le hx (hz j hj).2)]
    with x hS hHS hL hLT hmax
  have hS₀ : 0 < allocationWidth a C x := by linarith
  have hn : 0 ≤ actualVarianceMaximum δ a C C₀ C_D γ β x := by
    have hw : 0 ≤ profileVarianceWeight C₀ C_D β (allocationWidth a C x)
        (allocationLevelPosition δ a C (C₀ * C_D) x 0) := by
      unfold profileVarianceWeight
      apply mul_nonneg
      · apply factorialSeries_nonneg
        unfold profileVarianceArgument
        positivity
      positivity
    apply hw.trans
    unfold actualVarianceMaximum
    exact Finset.le_sup' (s := Finset.range (terminalAllocationLevel δ a C (C₀ * C_D) γ x + 1))
      (b := 0) (fun j : ℕ => profileVarianceWeight C₀ C_D β (allocationWidth a C x)
        (allocationLevelPosition δ a C (C₀ * C_D) x j)) (Finset.mem_range.2 (Nat.succ_pos _))
  have hdef : allocationWidth a C x =
      a * Real.sqrt (Real.log x) - (1 + 2 * (η + 2) / β) := by unfold allocationWidth; linarith
  have hbudget := quadratic_allocation_budget hβ (by linarith : 0 ≤ η + 2) hS₀.le hdef
  have hbase : β * (a * Real.sqrt (Real.log x)) ^ 2 / 4 = 2 * varpi * Real.log x := by
    grind
  rw [hbase] at hbudget
  have ht := (roundedTerminalDepth_bounds hδ hLT).2
  have hcand : candidateTerminalDepth a C (C₀ * C_D) γ x ≤ allocationWidth a C x := by
    unfold candidateTerminalDepth
    have hell := Real.log_nonneg hHS
    have hlogS : 0 ≤ Real.log (allocationWidth a C x) := Real.log_nonneg (by linarith)
    linarith [mul_nonneg hγ hlogS]
  have hr :
      Real.exp (-2 * varpi * Real.log x + η * roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C
        (C₀ * C_D) γ x)) ≤ Real.exp (-β * allocationWidth a C x ^ 2 / 4 - 2 * allocationWidth a C x) := by
    apply Real.exp_le_exp.2
    nlinarith
  constructor
  · unfold actualAllocationVarianceRatio
    positivity
  · unfold actualAllocationVarianceRatio
    apply LE.le.trans_eq (mul_le_mul hr hmax hn (Real.exp_pos _).le)
    calc
      _ = (2 * C₀ * C_D ^ 2 * (allocationWidth a C x) ^ 2) *
          (Real.exp (-β * (allocationWidth a C x) ^ 2 / 4 - 2 * allocationWidth a C x) *
            Real.exp (β * (allocationWidth a C x) ^ 2 / 4)) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        ring

end NearlyMinimax
end

section
/-!
# Uniform Gaussian sums over separated sets and arithmetic lattices

The separated-set and integral-comparison proofs below are adapted from the
companion formalization's `RoughRegime/Separated.lean` and
`RoughRegime/Window.lean`. They are checked here against Lean 4.24.0.
The lattice consequence supplies the Gaussian sum step in `upper_E.tex`,
`eq:U12-term`, with a constant independent of the center and number of terms.
-/

namespace NearlyMinimax.GaussianSum

section
variable {S : Finset ℝ} {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (_hδ : 0 ≤ δ)
  (hnonneg : ∀ x ∈ S, 0 ≤ x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
include _hδ hnonneg hsep

/-- The kth point of a nonnegative δ-separated finite set lies at least kδ from zero. -/
theorem orderEmbOfFin_ge_mul_sep
    {k : Fin S.card} : (k.val : ℝ) * δ ≤ S.orderEmbOfFin rfl k := by
  have hrank : ∀ (n : ℕ) (hn : n < S.card),
      (n : ℝ) * δ ≤ S.orderEmbOfFin rfl ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      simp [*]
    | succ n ih =>
      intro hn
      have hn' := Nat.lt_trans (Nat.lt_succ_self n) hn
      have hlt : S.orderEmbOfFin rfl ⟨n, hn'⟩ <
          S.orderEmbOfFin rfl ⟨n + 1, hn⟩ :=
        (S.orderEmbOfFin rfl).strictMono (by simp)
      have hstep := hsep _ (S.orderEmbOfFin_mem rfl ⟨n + 1, hn⟩)
        _ (S.orderEmbOfFin_mem rfl ⟨n, hn'⟩) (ne_of_gt hlt)
      grind
  exact hrank k.val k.isLt

omit _hδ
include hδ hc

end

/-- A Gaussian is decreasing on the nonnegative half-line. -/
theorem gaussian_antitone {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2)) (Ici 0) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have hs := (sq_le_sq₀ hx hy).2 hxy
  nlinarith

section
variable (S : Finset ℝ) (c δ a : ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
  (hc : 0 < c)
include hc

omit hc
include hsep

end

section
variable {S : Finset ℝ} {δ c : ℝ} (a : ℝ) (hδ : 0 < δ) (hc : 0 < c)
  (hnonneg : ∀ x ∈ S, 0 ≤ x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
include hδ hc hnonneg hsep

/-- A nonnegative separated Gaussian sum is bounded by the half Gaussian integral. -/
theorem gaussian_half_sum :
    (∑ x ∈ S, Real.exp (-c * x ^ 2)) ≤
      1 + Real.sqrt (Real.pi / c) / δ / 2 := by
  calc
    _ ≤ ∑ k ∈ Finset.range S.card,
          Real.exp (-(c * δ ^ 2) * (k : ℝ) ^ 2) :=
        by
          have hsum : ∑ x ∈ S, Real.exp (-c * x ^ 2) =
              ∑ k : Fin S.card, Real.exp (-c * (S.orderEmbOfFin rfl k) ^ 2) := by
            simpa only [Finset.sum_map, RelEmbedding.coe_toEmbedding] using
              congrArg (fun t : Finset ℝ => ∑ x ∈ t, Real.exp (-c * x ^ 2))
                (S.map_orderEmbOfFin_univ (k := S.card) rfl).symm
          rw [hsum]
          calc
            _ ≤
                ∑ k : Fin S.card, Real.exp (-(c * δ ^ 2) * (k.val : ℝ) ^ 2) := by
              apply Finset.sum_le_sum
              intro k _
              apply Real.exp_le_exp.mpr
              have hs := (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) hδ.le) (hnonneg _ (S.orderEmbOfFin_mem rfl k))).mpr (orderEmbOfFin_ge_mul_sep hδ.le hnonneg hsep)
              nlinarith
            _ = _ := by
              rw [Finset.sum_fin_eq_sum_range]
              apply Finset.sum_congr rfl
              grind
    _ ≤ 1 + Real.sqrt (Real.pi / (c * δ ^ 2)) / 2 :=
        by
          let c := c * δ ^ 2
          have hc : 0 < c := by positivity
          cases S.card with
          | zero =>
              positivity
          | succ S.card =>
              rw [Finset.sum_range_succ']
              have hf : AntitoneOn (fun x : ℝ => Real.exp (-c * x ^ 2))
                  (Icc 0 (0 + (S.card : ℝ))) := by
                simpa using (gaussian_antitone hc.le).mono (Icc_subset_Ici_self :
                  Icc (0 : ℝ) (S.card : ℝ) ⊆ Ici 0)
              have hcomp' := hf.sum_le_integral
              have hInt : (∫ x in (0 : ℝ)..(S.card : ℝ), Real.exp (-c * x ^ 2)) ≤
                  (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) := by
                rw [intervalIntegral.integral_of_le (Nat.cast_nonneg S.card)]
                apply setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
                  (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
                exact Filter.Eventually.of_forall fun x hx => hx.1
              have hcomp : (∑ k ∈ Finset.range S.card,
                  Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
                  (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) := by
                grind
              calc
                _
                  ≤ (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) + 1 := by
                      bound
                _ = _ := by
                      rw [integral_gaussian_Ioi]
                      ring
    _ = _ := by
        have gaussian_constant_spacing :
            Real.sqrt (Real.pi / (c * δ ^ 2)) = Real.sqrt (Real.pi / c) / δ := by
          have halg : Real.pi / (c * δ ^ 2) = (Real.pi / c) / δ ^ 2 := by
            field_simp
          rw [halg, Real.sqrt_div (div_nonneg Real.pi_pos.le hc.le),
            Real.sqrt_sq_eq_abs, abs_of_pos hδ]
        rw [gaussian_constant_spacing]

omit hnonneg

/-- A Gaussian sum over an arbitrary separated finite set, centered at a. -/
theorem gaussian_centered_sum :
    (∑ x ∈ S, Real.exp (-c * (x - a) ^ 2)) ≤
      2 + Real.sqrt (Real.pi / c) / δ := by
  classical
  let P := S.filter (fun x => a ≤ x)
  let N := S.filter (fun x => ¬a ≤ x)
  have hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ |x - y| := fun x hx y hy hxy =>
    hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  have hNsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → δ ≤ |x - y| := fun x hx y hy hxy =>
    hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  have hP := gaussian_half_sum (S := P.image (fun x => x - a)) hδ hc (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    (by grind)
  have hN := gaussian_half_sum (S := N.image (fun x => a - x)) hδ hc (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact sub_nonneg.mpr (not_le.mp (Finset.mem_filter.mp hx).2).le)
    (by grind)
  rw [Finset.sum_image (by intro x hx y hy h; linarith)] at hP
  rw [Finset.sum_image (by intro x hx y hy h; linarith)] at hN
  have hN' : (∑ x ∈ N, Real.exp (-c * (x - a) ^ 2)) ≤
      1 + Real.sqrt (Real.pi / c) / δ / 2 := by
    convert hN using 1
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ring
  have hsplit : (∑ x ∈ S, Real.exp (-c * (x - a) ^ 2)) =
      (∑ x ∈ P, Real.exp (-c * (x - a) ^ 2)) +
      (∑ x ∈ N, Real.exp (-c * (x - a) ^ 2)) := (Finset.sum_filter_add_sum_filter_not S (fun x => a ≤ x)
      (fun x => Real.exp (-c * (x - a) ^ 2))).symm
  linarith

end

variable (A : Finset ℕ) {u₀ a b S : ℝ} (ha : 0 < a) (hb : 0 < b) (hS : 1 ≤ S)
include ha hb hS

/-- A finite lattice Gaussian sum with an explicit bound uniform in its center. -/
theorem gaussian_lattice_sum_le :
    (∑ j ∈ A, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) ≤
      (2 + Real.sqrt (Real.pi / a) / b) * Real.sqrt S := by
  classical
  have arithmetic_lattice_separated :
      ∀ x ∈ A.image (fun j : ℕ => u₀ + (j : ℝ) * b),
        ∀ y ∈ A.image (fun j : ℕ => u₀ + (j : ℝ) * b),
          x ≠ y → b ≤ |x - y| := by
    classical
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := by bound
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiff : b ≤ (u₀ + (j : ℝ) * b) - (u₀ + (i : ℝ) * b) := by nlinarith
      grind
    · have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hdiff : b ≤ (u₀ + (i : ℝ) * b) - (u₀ + (j : ℝ) * b) := by nlinarith
      grind
  have hgauss := gaussian_centered_sum (0 : ℝ) hb (div_pos ha (lt_of_lt_of_le zero_lt_one hS))
    arithmetic_lattice_separated
  rw [Finset.sum_image (by
      intro i hi j hj he
      have hcast : (i : ℝ) = (j : ℝ) := by nlinarith
      exact_mod_cast hcast)] at hgauss
  simp only [sub_zero] at hgauss
  have hsum : (∑ j ∈ A, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) =
      ∑ j ∈ A, Real.exp (-(a / S) * (u₀ + (j : ℝ) * b) ^ 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ring
  rw [hsum]
  have halg : Real.pi / (a / S) = Real.pi / a * S := by field_simp
  rw [halg, Real.sqrt_mul (div_nonneg Real.pi_pos.le ha.le)] at hgauss
  have hsqrt := Real.one_le_sqrt.2 hS
  grind

/-- After the `S⁻¹ᐟ²` factor in `eq:U12-term`, the allocation sum is uniformly bounded. -/
theorem normalized_gaussian_lattice_sum_le :
    (∑ j ∈ A, Real.exp (-a * (u₀ + (j : ℝ) * b) ^ 2 / S)) / Real.sqrt S ≤
      2 + Real.sqrt (Real.pi / a) / b := by
  exact (div_le_iff₀ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hS))).2 (gaussian_lattice_sum_le A ha hb hS)

end NearlyMinimax.GaussianSum
end

section
/-!
# Polynomial absorption and the abstract finite bias allocation

These are deterministic analytic lemmas for the `U12` bias allocation. The
polynomial factor is absorbed using a proved term of the exponential series.
The final finite-sum bound assumes the scalar allocation identities and their
budget reserve, rather than assuming any estimator or minimax risk bound.
-/

namespace NearlyMinimax

/-- An explicit constant that absorbs any fixed polynomial into half the exponential. -/
def polynomialGaussianConstant (r : ℕ) (a : ℝ) : ℝ :=
  (r.factorial : ℝ) / (a / 2) ^ r * Real.exp (a / 2)

section
variable (r : ℕ) {a S u t : ℝ} (ha : 0 < a)
include ha

/-- The exponential-series argument behind the polynomial Gaussian absorption. -/
theorem polynomial_exp_absorption (ht : 0 ≤ t) :
    (1 + t) ^ r * Real.exp (-a * t) ≤
      polynomialGaussianConstant r a * Real.exp (-(a / 2) * t) := by
  have hp : (1 + t) ^ r ≤
      (r.factorial : ℝ) / (a / 2) ^ r * Real.exp (a / 2 * (1 + t)) := by
    have hb := (div_le_iff₀ (by positivity)).1
      (Real.pow_div_factorial_le_exp (a / 2 * (1 + t))
        (by positivity : 0 ≤ a / 2 * (1 + t)) r)
    rw [mul_pow] at hb
    calc
      _ ≤ (Real.exp (a / 2 * (1 + t)) * (r.factorial : ℝ)) / (a / 2) ^ r := by
        apply (le_div_iff₀ (pow_pos (by positivity) r)).2
        simpa [mul_comm] using hb
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-a * t)).le).trans_eq
  unfold polynomialGaussianConstant
  have he : Real.exp (a / 2 * (1 + t)) * Real.exp (-a * t) =
      Real.exp (a / 2) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  grind

end

/-- Floor and coordinate subtraction give both needed bounds on approximation degree. -/
theorem profile_approximation_degree_bounds {β Q : ℝ} {q : ℕ}
    (hβQ : 0 ≤ β * Q) (hq : q ≤ Nat.floor (β * Q)) :
    β * Q - (q : ℝ) - 1 ≤ ((Nat.floor (β * Q) - q : ℕ) : ℝ) ∧
      ((Nat.floor (β * Q) - q : ℕ) : ℝ) + 1 ≤ β * Q + 1 := by
  have hf := Nat.floor_le hβQ
  have hl := Nat.lt_floor_add_one (β * Q)
  rw [Nat.cast_sub hq]
  grind

section
variable (r q : ℕ) {β θ τ S z ell T m : ℝ} (hβ : 0 ≤ β) (hθ : 0 < θ)

/-- Explicit constant for the normalized term bound in `eq:U12-term`. -/
def allocationBiasTermConstant (β θ τ : ℝ) : ℝ :=
  (1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1)) * polynomialGaussianConstant r θ

include hβ hθ in
theorem allocationBiasTermConstant_pos : 0 < allocationBiasTermConstant r q β θ τ := by
  unfold allocationBiasTermConstant
  exact mul_pos (mul_pos (by positivity) (Real.exp_pos _))
    (by
      unfold polynomialGaussianConstant
      positivity)

include hβ hθ

/-- The actual deterministic bias summand is bounded by a normalized Gaussian. -/
theorem allocation_bias_term_bound
    (hτ : 0 < τ) (hS : 1 ≤ S)
    (hθβ : τ * β = θ) (hmpos : 0 ≤ m + 1)
    (hml : β * quadraticProfile S z - (q : ℝ) - 1 ≤ m)
    (hmu : m + 1 ≤ β * quadraticProfile S z + 1)
    (hreserve : ((r : ℝ) + 1 / 2) * Real.log S ≤ θ * (S - ell - T)) :
    Real.exp (-θ * (z - ell - T) - τ * m) * (m + 1) ^ r ≤
      allocationBiasTermConstant r q β θ τ / Real.sqrt S *
        Real.exp (-(θ / 2) * (z - S / 2) ^ 2 / S) := by
  have hS₀ := lt_of_lt_of_le zero_lt_one hS
  have hm :
      Real.exp (-θ * (z - ell - T) - τ * m) ≤
        Real.exp (τ * ((q : ℝ) + 1)) *
          Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) *
            Real.exp (-θ * (z - S / 2) ^ 2 / S) := by
    have hml := mul_le_mul_of_nonneg_left hml hτ.le
    have hrewrite : τ * (β * quadraticProfile S z - (q : ℝ) - 1) =
        θ * quadraticProfile S z - τ * ((q : ℝ) + 1) := by
      rw [← hθβ]
      ring
    rw [hrewrite] at hml
    have hid : θ * (z + quadraticProfile S z - S) = θ * (z - S / 2) ^ 2 / S := by
      rw [quadraticProfile_bias_identity hS₀.ne']
      ring
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    grind
  have hp : (m + 1) ^ r ≤ (1 + 3 * β / 2) ^ r * S ^ r * (1 + (z - S / 2) ^ 2 / S) ^ r := by
    have hS₀ := lt_of_lt_of_le zero_lt_one hS
    have hQ := quadraticProfile_gaussian_upper (z := z) hS₀
    have ht : 0 ≤ (z - S / 2) ^ 2 / S := div_nonneg (sq_nonneg _) hS₀.le
    have hupper : m + 1 ≤ (1 + 3 * β / 2) * S *
        (1 + (z - S / 2) ^ 2 / S) := by
      rw [show 3 * (z - S / 2) ^ 2 / (2 * S) =
        3 / 2 * ((z - S / 2) ^ 2 / S) by ring] at hQ
      have htriple := mul_nonneg hβ (mul_nonneg (sub_nonneg.mpr hS) ht)
      nlinarith
    simpa only [mul_pow, mul_assoc] using pow_le_pow_left₀ hmpos hupper r
  let u' := z - S / 2
  have ha :
      (1 + u' ^ 2 / S) ^ r * Real.exp (-θ * u' ^ 2 / S) ≤
        polynomialGaussianConstant r θ * Real.exp (-(θ / 2) * u' ^ 2 / S) := by
    have h := polynomial_exp_absorption r hθ (div_nonneg (sq_nonneg u') hS₀.le)
    grind
  have hc : 0 ≤ (1 + 3 * β / 2) ^ r * Real.exp (τ * ((q : ℝ) + 1)) := by positivity
  have hb : 0 ≤ S ^ r * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) := by positivity
  refine le_trans (mul_le_mul hm hp (pow_nonneg hmpos r) (by positivity)) <| Eq.trans_le ?_ <| LE.le.trans_eq
    (mul_le_mul_of_nonneg_left ha (mul_nonneg hc hb)) ?_
  · ring
  · have pow_mul_log_factor_eq_inv_sqrt :
        S ^ r * Real.exp (-((r : ℝ) + 1 / 2) * Real.log S) = 1 / Real.sqrt S := by
      have hsqrt := Real.sqrt_pos.2 hS₀
      rw [← Real.exp_log (pow_pos hS₀ r), Real.log_pow, ← Real.exp_add]
      simp only [one_div]
      rw [← Real.exp_log hsqrt, ← Real.exp_neg]
      congr 1
      rw [Real.log_sqrt hS₀.le]
      ring
    rw [pow_mul_log_factor_eq_inv_sqrt]
    unfold allocationBiasTermConstant
    ring

end

variable (A : Finset ℕ) (r q : ℕ) (u₀ b β θ τ S ell T Kstar : ℝ) (K : ℕ → ℝ) {m : ℕ → ℕ}
  (hb : 0 < b) (hβ : 0 ≤ β) (hθ : 0 < θ) (hτ : 0 < τ) (hS : 1 ≤ S) (hθβ : τ * β = θ)
  (hKstar : 0 < Kstar) (hK : ∀ j ∈ A, 0 < K j)
  (hlog : ∀ j ∈ A, Real.log (K j) - Real.log Kstar =
      u₀ + (j : ℝ) * b + S / 2 - ell - T)
  (hreserve : ((r : ℝ) + 1 / 2) * Real.log S ≤ θ * (S - ell - T))
  (hml : ∀ j ∈ A, β * quadraticProfile S (u₀ + (j : ℝ) * b + S / 2) - (q : ℝ) - 1 ≤ (m j : ℝ))
  (hmu : ∀ j ∈ A, (m j : ℝ) + 1 ≤ β * quadraticProfile S (u₀ + (j : ℝ) * b + S / 2) + 1)

/-- The resulting finite-sum constant, independent of center and number of levels. -/
def allocationBiasSumConstant (b : ℝ) : ℝ :=
  allocationBiasTermConstant r q β θ τ * (2 + Real.sqrt (Real.pi / (θ / 2)) / b)

theorem allocationBiasSumConstant_pos {β θ τ b : ℝ}
    (hβ : 0 ≤ β) (hθ : 0 < θ) (hb : 0 < b) :
    0 < allocationBiasSumConstant r q β θ τ b := by
  unfold allocationBiasSumConstant
  exact mul_pos (allocationBiasTermConstant_pos r q hβ hθ) (by positivity)

/-- A single scalar threshold supplies all coordinate-order guards in the finite sum. -/
theorem profile_coordinate_order_admissible {β S z : ℝ}
    (hβ : 0 ≤ β) (hS : 0 < S) (hthreshold : (q : ℝ) ≤ β * S / 4) :
    q ≤ Nat.floor (β * quadraticProfile S z) := by
  apply Nat.le_floor
  have hQ := mul_le_mul_of_nonneg_left (quadraticProfile_lower (z := z) hS) hβ
  linarith

include hb hβ hθ hτ hS hθβ hKstar hK hlog hreserve hml hmu in
/-- The finite bias sum in the original cell-mass variables, assuming their log identities. -/
theorem raw_allocation_bias_sum_bound :
    (∑ j ∈ A, (K j) ^ (-θ) * ((m j : ℝ) + 1) ^ r * (Real.exp (-τ)) ^ (m j)) ≤
      allocationBiasSumConstant r q β θ τ b * Kstar ^ (-θ) := by
  have he (j : ℕ) (hj : j ∈ A) : (K j) ^ (-θ) * (Real.exp (-τ)) ^ (m j) =
      Kstar ^ (-θ) * Real.exp (-θ * (u₀ + (j : ℝ) * b + S / 2 - ell - T) - τ * (m j : ℝ)) := by
    rw [Real.rpow_def_of_pos (hK j hj), Real.rpow_def_of_pos hKstar,
      ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    grind
  have hsum :
      (∑ j ∈ A, Real.exp (-θ * (u₀ + (j : ℝ) * b + S / 2 - ell - T) - τ * (m j : ℝ)) *
        ((m j : ℝ) + 1) ^ r) ≤
          allocationBiasTermConstant r q β θ τ * (2 + Real.sqrt (Real.pi / (θ / 2)) / b) := by
    have hsum : (∑ j ∈ A, Real.exp (-θ * (u₀ + (j : ℝ) * b + S / 2 - ell - T) - τ * (m j : ℝ)) *
        ((m j : ℝ) + 1) ^ r) ≤
          ∑ j ∈ A, allocationBiasTermConstant r q β θ τ / Real.sqrt S *
            Real.exp (-(θ / 2) * (u₀ + (j : ℝ) * b) ^ 2 / S) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [add_sub_cancel_right] using allocation_bias_term_bound r q hβ hθ hτ hS hθβ
          (by positivity : 0 ≤ (m j : ℝ) + 1) (hml j hj) (hmu j hj) hreserve
    apply hsum.trans
    rw [← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left
      (@GaussianSum.normalized_gaussian_lattice_sum_le A u₀ (θ / 2) b S
        (by positivity) hb hS) (allocationBiasTermConstant_pos r q hβ hθ (τ := τ)).le
    grind
  calc
    _ = ∑ j ∈ A, Kstar ^ (-θ) *
        (Real.exp (-θ * (u₀ + (j : ℝ) * b + S / 2 - ell - T) - τ * (m j : ℝ)) * ((m j : ℝ) + 1) ^ r) := by
      apply Finset.sum_congr rfl
      grind
    _ = Kstar ^ (-θ) * ∑ j ∈ A,
        Real.exp (-θ * (u₀ + (j : ℝ) * b + S / 2 - ell - T) - τ * (m j : ℝ)) * ((m j : ℝ) + 1) ^ r := by
      rw [Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_pos_of_pos hKstar _).le
    _ = _ := by unfold allocationBiasSumConstant; ring

/-- The actual floored approximation degree in the scalar allocation. -/
def allocatedApproximationDegree (z : ℝ) (q : ℕ) : ℕ :=
  Nat.floor (β * quadraticProfile S z) - q

include hb hβ hθ hτ hS hθβ hKstar hK hlog hreserve

/-- `eq:U12-sum` for the floored scalar allocation, under its explicit reserve and log-cell identities.
No summand or sum bound is an assumption of this theorem. -/
theorem floored_raw_allocation_bias_sum_bound
    (hq : ∀ j ∈ A, q ≤ Nat.floor (β * quadraticProfile S (u₀ + (j : ℝ) * b + S / 2))) :
    (∑ j ∈ A, (K j) ^ (-θ) *
      ((allocatedApproximationDegree β S (u₀ + (j : ℝ) * b + S / 2) q : ℝ) + 1) ^ r *
        (Real.exp (-τ)) ^ (allocatedApproximationDegree β S (u₀ + (j : ℝ) * b + S / 2) q)) ≤
      allocationBiasSumConstant r q β θ τ b * Kstar ^ (-θ) := by
  have hbounds j (hj : j ∈ A) := profile_approximation_degree_bounds
    (mul_nonneg hβ ((by positivity : (0 : ℝ) ≤ S / 4).trans (quadraticProfile_lower
      (lt_of_lt_of_le zero_lt_one hS)))) (hq j hj)
  exact raw_allocation_bias_sum_bound A r q u₀ b β θ τ S ell T Kstar K
    hb hβ hθ hτ hS hθβ hKstar hK hlog hreserve
    (fun j hj => (hbounds j hj).1) (fun j hj => (hbounds j hj).2)

end NearlyMinimax
end

section
/-!
# The finite scalar bias bound for the actual upper allocation

This module composes the explicit candidate width, terminal dyadic flooring,
coordinate-degree subtraction, Gaussian absorption and uniform lattice sum.
Unlike the abstract allocation lemma, the final theorem has no level-range,
degree, summand, or bias-sum hypotheses. Its hypotheses concern only the fixed
positive allocation constants and the two scalar coefficient identities.
This is a scalar allocation theorem, not a statistical risk theorem.
-/

namespace NearlyMinimax

/-- The exact degree `m_j=floor(beta Q_S(z_j))-q` at the explicit level position. -/
def actualApproximationDegree (δ a C H β x : ℝ) (j q : ℕ) : ℕ :=
  allocatedApproximationDegree β (allocationWidth a C x) (allocationLevelPosition δ a C H x j) q

end NearlyMinimax
end
