module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part17
public import NearlyMinimax.Part28
public import NearlyMinimax.Part31
public import NearlyMinimax.Part32

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Matrix
open scoped Matrix.Norms.L2Operator
def dyadicPopulationPilotSum (C θ J) (m : ℕ → ℕ) (t) (w : Covariate d × Covariate d) :=
  ∑ j ∈ Finset.range (J + 1),
    dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationRawPolynomial C θ j w.1 t (m j)

def dyadicPopulationCoefficients (C : ModelConstants d) (θ : RegressionParameter d)
    (J : ℕ) (m : ℕ → ℕ) (w : Covariate d × Covariate d) : PairVector :=
  WithLp.toLp 2 ![1, -1 + dyadicPopulationPilotSum C θ J m true w,
    -dyadicPopulationPilotSum C θ J m false w]

theorem finite_row_abs_dot_le_pi_norm [Fintype ι] (row v : ι → ℝ) :
    |row ⬝ᵥ v| ≤ (∑ i, |row i|) * ‖v‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |row i| * ‖v‖ := by
      gcongr with i
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i)
        (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem dyadic_geometric_sum_le (J) :
    ∑ j ∈ Finset.range (J + 1), 2 ^ j ≤ (2 : ℝ) ^ (J + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ _ (J + 1)]
    linarith

theorem dyadicPilotRow_total_abs_le (J x y)
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) (hc : y ∈ dyadicPilotCell J x) :
    ∑ j ∈ Finset.range (J + 1), ∑ i, |dyadicPilotRow (ℓ := ℓ) j x y i| ≤
      2 * anchoredDimension d ℓ * Real.sqrt d := by
  calc
    _ ≤ ∑ j ∈ Finset.range _,
      anchoredDimension d ℓ * 2 ^ j * Real.sqrt _ * (2 ^ J)⁻¹ := by
      gcongr with j hj
      exact dyadicPilotRow_sum_abs_le_fine_cell j J (by grind) x y hx hy hc
    _ = _ := by
      rw [Finset.mul_sum]
      ring
    _ ≤ anchoredDimension d ℓ * Real.sqrt d * (2 ^ J)⁻¹ * 2 ^ (J + 1) :=
      mul_le_mul_of_nonneg_left (dyadic_geometric_sum_le J) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem dyadicPopulationPilotSum_measurable (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (J m t) :
    Measurable (dyadicPopulationPilotSum C θ J m t) := by
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro i _
  exact (dyadicAnchoredFeature_joint_measurable j _).mul
    (((by
      apply measurable_pi_iff.mpr
      intro i
      exact (MvPolynomial.continuous_eval _).measurable.comp
          (dyadicIncrementRawMean_measurable C θ hθ j) : Measurable fun x => dyadicPopulationRawPolynomial C θ j x t (m j))).eval (a := i).comp measurable_fst)

theorem dyadicPopulationCoefficients_measurable (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (J m) :
    Measurable (dyadicPopulationCoefficients C θ J m) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i
  · simp
  · exact measurable_const.add (dyadicPopulationPilotSum_measurable C θ hθ J m true)
  · exact (dyadicPopulationPilotSum_measurable C θ hθ J m false).neg
end

def quadraticProfile (S z : ℝ) := S / 4 + (S - z) ^ 2 / S

theorem quadraticProfile_lower (hS : 0 < S) :
    S / 4 ≤ quadraticProfile S z := le_add_of_nonneg_right (by positivity)

end NearlyMinimax

namespace NearlyMinimax.GaussianSum

/-- Translating a separated finite set preserves its separation. -/
theorem separated_translate (S : Finset ℝ) (δ a)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∀ u ∈ S.image fun x => x - a, ∀ v ∈ S.image fun x => x - a,
      u ≠ v → δ ≤ |u - v| := by
  grind

/-- Reflection about a center preserves separation. -/
theorem separated_reflect (S : Finset ℝ) (δ a)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∀ u ∈ S.image fun x => a - x, ∀ v ∈ S.image fun x => a - x,
      u ≠ v → δ ≤ |u - v| := by
  grind

/-- A Gaussian sum over an arbitrary separated finite set, centered at a. -/
theorem gaussian_centered_sum (S a)
    (hδ : 0 < δ) (hc : 0 < c)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    ∑ x ∈ S, Real.exp (-c * (x - a) ^ 2) ≤
      2 + Real.sqrt (Real.pi / c) / δ := by
  classical
  let P := S.filter fun x => a ≤ x
  let N := S.filter fun x => ¬a ≤ x
  have hPnonneg : ∀ u ∈ P.image fun x => x - a, 0 ≤ u := by
    grind
  have hNnonneg : ∀ u ∈ N.image fun x => a - x, 0 ≤ u := by
    grind
  have gaussian_half_sum (S) (hnonneg : ∀ x ∈ S, 0 ≤ x) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : ∑ x ∈ S, Real.exp (-c * x ^ 2) ≤
    1 + Real.sqrt (Real.pi / c) / δ / 2 := by
    have gaussian_sum_range_le (c) (hc : 0 < c) : ∑ k ∈ Finset.range S.card, Real.exp (-c * k ^ 2) ≤
      1 + Real.sqrt (Real.pi / c) / 2 := by
      cases S.card with
      | zero =>
          positivity
      | succ S.card =>
          rw [Finset.sum_range_succ']
          have hf : AntitoneOn (fun x => Real.exp (-c * x ^ 2))
              (Icc 0 (0 + S.card)) := ((by
                intro x hx y hy hxy
                apply Real.exp_le_exp.mpr
                have hs : x ^ 2 ≤ y ^ 2 := by gcongr
                nlinarith : AntitoneOn (fun x => Real.exp (-c * x ^ 2)) (Ici 0))).mono (by grind)
          have hcomp' := hf.sum_le_integral
          have hInt : ∫ x in 0..S.card, Real.exp (-c * x ^ 2) ≤
              ∫ x in Ioi 0, Real.exp (-c * x ^ 2) := by
            rw [intervalIntegral.integral_of_le (Nat.cast_nonneg S.card)]
            apply setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
              (Filter.Eventually.of_forall fun x => by positivity)
            exact Filter.Eventually.of_forall fun x hx => hx.1
          have hcomp : ∑ k ∈ Finset.range S.card,
              Real.exp (-c * (k + 1) ^ 2) ≤
              ∫ x in Ioi 0, Real.exp (-c * x ^ 2) := by
            grind
          calc
            _
              ≤ (∫ x in Ioi 0, Real.exp (-c * x ^ 2)) + 1 := by
                  simp_all
            _ = _ := by
                  rw [integral_gaussian_Ioi]
                  ring
    calc
      _ ≤ _ :=
          (by
            have hsum := by
              simpa only [Finset.sum_map, RelEmbedding.coe_toEmbedding] using
                congrArg (fun t => ∑ x ∈ t, Real.exp (-c * x ^ 2))
                  (S.map_orderEmbOfFin_univ rfl).symm
            rw [hsum]
            calc
              _ ≤
                  ∑ k : Fin S.card, Real.exp (-c * δ ^ 2 * k.val ^ 2) := by
                apply Finset.sum_le_sum
                intro k _
                apply Real.exp_le_exp.mpr
                have hs := (sq_le_sq₀ (by positivity) (hnonneg _ (S.orderEmbOfFin_mem rfl k))).mpr ((by
                  have hrank : ∀ n (hn : n < S.card),
                      n * δ ≤ S.orderEmbOfFin rfl ⟨n, hn⟩ := by
                    intro n
                    induction n with
                    | zero =>
                      simp_all
                    | succ n ih =>
                      intro hn
                      have hlt : S.orderEmbOfFin rfl ⟨n, by omega⟩ <
                          S.orderEmbOfFin rfl ⟨n + 1, hn⟩ :=
                        by simp
                      have hstep := hsep _ (by simp)
                        _ (by simp) (ne_of_gt hlt)
                      grind
                  grind : k.val * δ ≤ S.orderEmbOfFin rfl k))
                nlinarith
              _ = _ := by
                rw [Finset.sum_fin_eq_sum_range]
                apply Finset.sum_congr rfl
                grind : ∑ x ∈ S, Real.exp (-c * x ^ 2) ≤
            ∑ k ∈ Finset.range S.card, Real.exp (-(c * δ ^ 2) * k ^ 2))
      _ ≤ _ :=
          gaussian_sum_range_le _ (by positivity)
      _ = _ := by
          rw [(by
            have halg : Real.pi / (c * δ ^ 2) = Real.pi / c / δ ^ 2 := by
              field_simp
            rw [halg, Real.sqrt_div (by positivity),
              Real.sqrt_sq_eq_abs, abs_of_pos hδ] : Real.sqrt (Real.pi / (c * δ ^ 2)) = Real.sqrt (Real.pi / c) / δ)]
  have hP := gaussian_half_sum _ hPnonneg
    (by grind)
  have hN := gaussian_half_sum _ hNnonneg
    (by grind)
  rw [Finset.sum_image (by simp)] at hP
  rw [Finset.sum_image (by simp)] at hN
  have hN' : ∑ x ∈ N, Real.exp (-c * (x - a) ^ 2) ≤
      1 + Real.sqrt (Real.pi / c) / δ / 2 := by
    grind
  have hsplit : ∑ x ∈ S, Real.exp (-c * (x - a) ^ 2) =
      ∑ x ∈ P, Real.exp (-c * (x - a) ^ 2) +
      ∑ x ∈ N, Real.exp (-c * (x - a) ^ 2) := (Finset.sum_filter_add_sum_filter_not S _
      _).symm
  linarith

/-- After the `S⁻¹ᐟ²` factor in `eq:U12-term`, the allocation sum is uniformly bounded. -/
theorem normalized_gaussian_lattice_sum_le (A : Finset ℕ) (u₀ a b S)
    (ha : 0 < a) (hb : 0 < b) (hS : 1 ≤ S) :
    (∑ j ∈ A, Real.exp (-a * (u₀ + j * b) ^ 2 / S)) / Real.sqrt S ≤
      2 + Real.sqrt (Real.pi / a) / b := (div_le_iff₀ (by positivity)).2 ((by
        classical
        have hgauss := gaussian_centered_sum
          _ 0 hb (div_pos ha (lt_of_lt_of_le zero_lt_one hS))
          ((by
            classical
            intro x hx y hy hxy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            have hij : i ≠ j := by grind
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hcast : i + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have hdiff : b ≤ u₀ + j * b - (u₀ + i * b) := by nlinarith
              grind
            · have hcast : j + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              have hdiff : b ≤ u₀ + i * b - (u₀ + j * b) := by nlinarith
              grind : ∀ x ∈ A.image fun j : ℕ => u₀ + (j : ℝ) * b,
            ∀ y ∈ A.image fun j : ℕ => u₀ + j * b,
              x ≠ y → b ≤ |x - y|))
        rw [Finset.sum_image (by
          intro i hi j hj he
          have hcast : i = (j : ℝ) := by nlinarith
          simp_all)] at hgauss
        have halg : Real.pi / (a / S) = Real.pi / a * S := by field_simp
        rw [halg, Real.sqrt_mul (div_nonneg Real.pi_pos.le ha.le)] at hgauss
        have hsqrt := Real.one_le_sqrt.2 hS
        grind))

end NearlyMinimax.GaussianSum

namespace NearlyMinimax
/-- An explicit constant that absorbs any fixed polynomial into half the exponential. -/
def polynomialGaussianConstant (r a) :=
  r.factorial / (a / 2) ^ r * Real.exp (a / 2)

/-- The exponential-series argument behind the polynomial Gaussian absorption. -/
theorem polynomial_exp_absorption (r) (ha : 0 < a) (ht : 0 ≤ t) :
    (1 + t) ^ r * Real.exp (-a * t) ≤
      polynomialGaussianConstant r a * Real.exp (-(a / 2) * t) := by
  have hp : (1 + t) ^ r ≤
      r.factorial / (a / 2) ^ r * Real.exp (a / 2 * (1 + t)) := by
    have hb := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp (a / 2 * (1 + t))
    (by positivity) r)
    rw [mul_pow] at hb
    calc
      _ ≤ Real.exp _ * r.factorial / (a / 2) ^ r := by
        apply (le_div_iff₀ (pow_pos (by positivity) r)).2
        linarith
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-a * t)).le).trans_eq
  unfold polynomialGaussianConstant
  have he : Real.exp (a / 2 * (1 + t)) * Real.exp (-a * t) =
      Real.exp (a / 2) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring
  grind

/-- Floor and coordinate subtraction give both needed bounds on approximation degree. -/
theorem profile_approximation_degree_bounds (q)
    (hβQ : 0 ≤ β * Q) (hq : q ≤ Nat.floor (β * Q)) :
    β * Q - q - 1 ≤ ((Nat.floor (β * Q) - q : ℕ) : ℝ) ∧
      (Nat.floor (β * Q) - q : ℕ) + 1 ≤ β * Q + 1 := by
  have hf := Nat.floor_le hβQ
  have hl := Nat.lt_floor_add_one (β * Q)
  rw [Nat.cast_sub hq]
  grind

/-- The logarithmic reserve cancels `S^r` leaving the Gaussian normalizer. -/
theorem pow_mul_log_factor_eq_inv_sqrt (r : ℕ) (hS : 0 < S) :
    S ^ r * Real.exp (-(r + 1 / 2) * Real.log S) = 1 / Real.sqrt S := by
  rw [← Real.exp_log (pow_pos hS r), Real.log_pow, ← Real.exp_add]
  simp
  rw [← Real.exp_log (Real.sqrt_pos.2 hS), ← Real.exp_neg]
  rw [Real.log_sqrt hS.le]
  ring

/-- Explicit constant for the normalized term bound in `eq:U12-term`. -/
def allocationBiasTermConstant (r q : ℕ) (β θ τ) :=
  (1 + 3 * β / 2) ^ r * Real.exp (τ * (q + 1)) * polynomialGaussianConstant r θ

theorem allocationBiasTermConstant_pos (r q)
    (hβ : 0 ≤ β) (hθ : 0 < θ) : 0 < allocationBiasTermConstant r q β θ τ := mul_pos (by positivity)
    ((by
      unfold polynomialGaussianConstant
      positivity))

/-- The profile identity and degree lower bound produce the Gaussian decay. -/
theorem allocation_bias_mass_bound (r q : ℕ)
    (_hθ : 0 < θ) (hτ : 0 < τ) (hS : 0 < S) (hθβ : τ * β = θ)
    (hm : β * quadraticProfile S z - q - 1 ≤ m)
    (hreserve : (r + 1 / 2) * Real.log S ≤ θ * (S - ell - T)) :
    Real.exp (-θ * (z - ell - T) - τ * m) ≤
      Real.exp (τ * (q + 1)) *
        Real.exp (-(r + 1 / 2) * Real.log S) *
          Real.exp (-θ * (z - S / 2) ^ 2 / S) := by
  have hml := mul_le_mul_of_nonneg_left hm hτ.le
  have hid : θ * (z + quadraticProfile S z - S) = θ * (z - S / 2) ^ 2 / S := by
    rw [(by
      unfold quadraticProfile
      grind : z + quadraticProfile S z - S = (z - S / 2) ^ 2 / S)]
    ring
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  grind

/-- The actual deterministic bias summand is bounded by a normalized Gaussian. -/
theorem allocation_bias_term_bound (r q : ℕ)
    (hβ : 0 ≤ β) (hθ : 0 < θ) (hτ : 0 < τ) (hS : 1 ≤ S)
    (hθβ : τ * β = θ) (hmpos : 0 ≤ m + 1)
    (hml : β * quadraticProfile S z - q - 1 ≤ m)
    (hmu : m + 1 ≤ β * quadraticProfile S z + 1)
    (hreserve : (r + 1 / 2) * Real.log S ≤ θ * (S - ell - T)) :
    Real.exp (-θ * (z - ell - T) - τ * m) * (m + 1) ^ r ≤
      allocationBiasTermConstant r q β θ τ / Real.sqrt S *
        Real.exp (-(θ / 2) * (z - S / 2) ^ 2 / S) := by
  have hS₀ := lt_of_lt_of_le zero_lt_one hS
  have hm := allocation_bias_mass_bound r q hθ hτ hS₀ hθβ hml hreserve
  have hp : (m + 1) ^ r ≤ (1 + 3 * β / 2) ^ r * S ^ r *
    (1 + (z - S / 2) ^ 2 / S) ^ r := by
    have hQ : quadraticProfile S z ≤ S + 3 * (z - S / 2) ^ 2 / (2 * S) := by
      have h : S + 3 * (z - S / 2) ^ 2 / (2 * S) - quadraticProfile S z =
          (z + S / 2) ^ 2 / (2 * S) := by
        unfold quadraticProfile
        grind
      have hn : 0 ≤ (z + S / 2) ^ 2 / (2 * S) := by positivity
      linarith
    have ht : 0 ≤ (z - S / 2) ^ 2 / S := by positivity
    have hupper : m + 1 ≤ (1 + 3 * β / 2) * S *
        (1 + (z - S / 2) ^ 2 / S) := by
      rw [show 3 * (z - S / 2) ^ 2 / (2 * S) =
        3 / 2 * ((z - S / 2) ^ 2 / S) by ring] at hQ
      have htriple := mul_nonneg hβ (mul_nonneg (sub_nonneg.mpr hS) ht)
      nlinarith
    simpa [mul_pow] using pow_le_pow_left₀ hmpos hupper r
  have ha : (1 + (z - S / 2) ^ 2 / S) ^ r * Real.exp (-θ * (z - S / 2) ^ 2 / S) ≤
    polynomialGaussianConstant r θ * Real.exp (-(θ / 2) * (z - S / 2) ^ 2 / S) := by
    have h := polynomial_exp_absorption r hθ (div_nonneg (sq_nonneg (z - S / 2)) hS₀.le)
    grind
  calc
    _ ≤ Real.exp _ *
        Real.exp _ *
          Real.exp _ *
            ((1 + 3 * β / 2) ^ r * S ^ r * (1 + (z - S / 2) ^ 2 / S) ^ r) :=
      by gcongr
    _ = (1 + 3 * β / 2) ^ r * Real.exp _ *
        (S ^ r * Real.exp (-(r + 1 / 2) * Real.log S)) *
          ((1 + (z - S / 2) ^ 2 / S) ^ r * Real.exp (-θ * (z - S / 2) ^ 2 / S)) := by ring
    _ ≤ (1 + 3 * β / 2) ^ r * Real.exp _ *
        (S ^ r * Real.exp _) *
          (polynomialGaussianConstant r θ * Real.exp _) :=
      by gcongr
    _ = _ := by
      grind [pow_mul_log_factor_eq_inv_sqrt, allocationBiasTermConstant]

/-- The resulting finite-sum constant, independent of center and number of levels. -/
def allocationBiasSumConstant (r q β θ τ b) :=
  allocationBiasTermConstant r q β θ τ * (2 + Real.sqrt (Real.pi / (θ / 2)) / b)

/-- A single scalar threshold supplies all coordinate-order guards in the finite sum. -/
theorem profile_coordinate_order_admissible (q : ℕ)
    (hβ : 0 ≤ β) (hS : 0 < S) (hthreshold : (q : ℝ) ≤ β * S / 4) :
    q ≤ Nat.floor (β * quadraticProfile S z) := by
  apply Nat.le_floor
  have hQ := mul_le_mul_of_nonneg_left (quadraticProfile_lower (z := z) hS) hβ
  linarith

/-- The actual floored approximation degree in the scalar allocation. -/
def allocatedApproximationDegree (β S z q) :=
  Nat.floor (β * quadraticProfile S z) - q

/-- `eq:U12-sum` for the floored scalar allocation, under its explicit reserve and log-cell identities.
No summand or sum bound is an assumption of this theorem. -/
theorem floored_raw_allocation_bias_sum_bound (A : Finset ℕ) (r q : ℕ)
    (u₀ b β θ τ S ell T Kstar) (K : ℕ → ℝ)
    (hb : 0 < b) (hβ : 0 ≤ β) (hθ : 0 < θ) (hτ : 0 < τ) (hS : 1 ≤ S)
    (hθβ : τ * β = θ) (hKstar : 0 < Kstar)
    (hK : ∀ j ∈ A, 0 < K j)
    (hlog : ∀ j ∈ A, Real.log (K j) - Real.log Kstar =
      u₀ + j * b + S / 2 - ell - T)
    (hreserve : (r + 1 / 2) * Real.log S ≤ θ * (S - ell - T))
    (hq : ∀ j ∈ A, q ≤ Nat.floor (β * quadraticProfile S (u₀ + j * b + S / 2))) :
    ∑ j ∈ A, K j ^ (-θ) *
      (allocatedApproximationDegree β S (u₀ + j * b + S / 2) q + 1) ^ r *
        Real.exp (-τ) ^ allocatedApproximationDegree β S (u₀ + j * b + S / 2) q ≤
      allocationBiasSumConstant r q β θ τ b * Kstar ^ (-θ) := by
  have hbounds j hj := profile_approximation_degree_bounds q
    (mul_nonneg hβ ((by positivity : 0 ≤ S / 4).trans (quadraticProfile_lower (lt_of_lt_of_le zero_lt_one hS)))) (hq j hj)
  have raw_allocation_bias_sum_bound (m : ℕ → ℕ) (hml : ∀ j ∈ A, β * quadraticProfile S (u₀ + j * b + S / 2) - q - 1 ≤ m j) (hmu : ∀ j ∈ A, m j + 1 ≤ β * quadraticProfile S (u₀ + j * b + S / 2) + 1) : ∑ j ∈ A, K j ^ (-θ) * (m j + 1) ^ r * Real.exp (-τ) ^ m j ≤
    allocationBiasSumConstant r q β θ τ b * Kstar ^ (-θ) := by
    have he j (hj : j ∈ A) : K j ^ (-θ) * Real.exp (-τ) ^ m j =
        Kstar ^ (-θ) * Real.exp (-θ * (u₀ + j * b + S / 2 - ell - T) - τ * m j) := by
      rw [Real.rpow_def_of_pos (by grind), Real.rpow_def_of_pos hKstar,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      grind
    have hsum : ∑ j ∈ A, Real.exp (-θ * (u₀ + j * b + S / 2 - ell - T) - τ * m j) *
      (m j + 1) ^ r ≤
        allocationBiasTermConstant r q β θ τ * (2 + Real.sqrt (Real.pi / (θ / 2)) / b) := by
      have hterm j hj := allocation_bias_term_bound r q hβ hθ hτ hS hθβ
        (by positivity) (by grind) (hmu j hj) hreserve
      have hsum : ∑ j ∈ A, Real.exp (-θ * (u₀ + j * b + S / 2 - ell - T) - τ * m j) *
          (m j + 1) ^ r ≤
            ∑ j ∈ A, allocationBiasTermConstant r q β θ τ / Real.sqrt S *
              Real.exp (-(θ / 2) * (u₀ + j * b) ^ 2 / S) := by
        apply Finset.sum_le_sum
        grind
      apply hsum.trans
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (GaussianSum.normalized_gaussian_lattice_sum_le A u₀ (θ / 2) b S
        (by positivity) hb hS) (allocationBiasTermConstant_pos r q hβ hθ (τ := τ).le)
      grind
    calc
      _ = ∑ j ∈ A, Kstar ^ (-θ) *
          (Real.exp (-θ * (u₀ + j * b + S / 2 - ell - T) - τ * m j) * (m j + 1) ^ r) := by
        apply Finset.sum_congr rfl
        grind
      _ = Kstar ^ (-θ) * ∑ j ∈ A,
          Real.exp _ * (m j + 1) ^ r := by
        rw [Finset.mul_sum]
      _ ≤ Kstar ^ (-θ) *
          (allocationBiasTermConstant r q β θ τ * (2 + Real.sqrt _ / b)) :=
        by gcongr
      _ = _ := by unfold allocationBiasSumConstant; ring
  exact raw_allocation_bias_sum_bound
    _
    (fun j hj => (hbounds j hj).1) fun j hj => (hbounds j hj).2

theorem sq_div_sqrt_eq_mul_sqrt (hL : 0 < L) :
    L ^ 2 / Real.sqrt L = L * Real.sqrt L := by
  grind

/-- A uniform profile bound throughout all coarse and fine levels. -/
theorem quadraticProfile_degree_scale_bound
    (hL : 1 ≤ L) (hc : 0 < c) (hC : 0 ≤ C)
    (hSl : c * Real.sqrt L ≤ S) (hSu : S ≤ C * Real.sqrt L)
    (hzl : -L ≤ z) (hzu : z ≤ S) :
    quadraticProfile S z ≤ (C / 4 + (C + 1) ^ 2 / c) * L ^ (3 / 2 : ℝ) := by
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdenom : 0 < c * Real.sqrt L := mul_pos hc (Real.sqrt_pos.2 hL₀)
  have hsqrtL : Real.sqrt L ≤ L := by simp_all
  have hdiff : 0 ≤ S - z := sub_nonneg.2 hzu
  have hdiffup : S - z ≤ (C + 1) * L := by nlinarith
  have hsq : (S - z) ^ 2 ≤ ((C + 1) * L) ^ 2 := by gcongr
  have hterm : (S - z) ^ 2 / S ≤ (C + 1) ^ 2 / c * L * Real.sqrt L := by
    calc
      _ ≤ _ :=
        by gcongr
      _ ≤ _ :=
        div_le_div_of_nonneg_right hsq hdenom.le
      _ = (C + 1) ^ 2 / c * L ^ 2 / Real.sqrt L := by ring
      _ = _ := by grind
  unfold quadraticProfile
  rw [← (by
    calc
      _ = _ := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := (Real.rpow_add hL₀ 1 (1 / 2)).symm
      _ = _ := by norm_num : L * Real.sqrt L = L ^ (3 / 2 : ℝ))]
  nlinarith

/-- The explicit coefficient of the uniform maximum-degree bound. -/
def allocationDegreeCoefficient (a β : ℝ) :=
  β * (2 * a / 4 + (2 * a + 1) ^ 2 / (a / 2))

/-- The actual natural terminal level before spatial bandwidth rounding. -/
def terminalAllocationLevel (δ a C H γ x) :=
  Nat.floor ((Real.log x + candidateTerminalDepth a C H γ x) / δ)

/-- The actual shifted logarithmic position of a dyadic level. -/
def allocationLevelPosition (δ a C H x) (j : ℕ) :=
  δ * j - Real.log x + Real.log (H * allocationWidth a C x)

/-- The level-range bound follows directly from terminal flooring and the logarithmic correction. -/
theorem actual_allocation_level_range
    (hδ : 0 < δ) (hγ : 0 ≤ γ) (hS : 1 ≤ allocationWidth a C x)
    (hHS : 1 ≤ H * allocationWidth a C x)
    (hLT : 0 ≤ Real.log x + candidateTerminalDepth a C H γ x)
    (hj : j ≤ terminalAllocationLevel δ a C H γ x) :
    -Real.log x ≤ allocationLevelPosition δ a C H x j ∧
      allocationLevelPosition δ a C H x j ≤ allocationWidth a C x := by
  have hell := Real.log_nonneg hHS
  have hlogS := Real.log_nonneg hS
  have hjreal : j ≤ (terminalAllocationLevel δ a C H γ x : ℝ) := by gcongr
  have hum := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hLT hδ.le)) hδ.le
  have hmj := mul_le_mul_of_nonneg_left hjreal hδ.le
  have he : δ * ((Real.log x + candidateTerminalDepth a C H γ x) / δ) =
      Real.log x + candidateTerminalDepth a C H γ x := by field_simp
  rw [he] at hum
  unfold terminalAllocationLevel at hmj
  unfold allocationLevelPosition
  constructor
  · nlinarith
  · unfold candidateTerminalDepth at hum hmj
    nlinarith

/-- All actual dyadic level positions eventually satisfy the uniform profile range. -/
theorem eventually_actual_allocation_level_range
    (hδ : 0 < δ) (ha : 0 < a) (hH : 0 < H) (hγ : 0 ≤ γ) (C) :
    ∀ᶠ x : ℝ in atTop, ∀ j ∈ Finset.range (terminalAllocationLevel δ a C H γ x + 1),
      -Real.log x ≤ allocationLevelPosition δ a C H x j ∧
        allocationLevelPosition δ a C H x j ≤ allocationWidth a C x := by
  have hw := allocationWidth_tendsto_atTop ha C
  filter_upwards [hw.eventually (eventually_ge_atTop 1),
    (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_terminal_cell_log_nonneg ha hH C γ] with x hx hHx hLT
  grind [actual_allocation_level_range]

/-- The exact degree `m_j=floor(beta Q_S(z_j))-q` at the explicit level position. -/
def actualApproximationDegree (δ a C H β x j q) :=
  allocatedApproximationDegree β (allocationWidth a C x) (allocationLevelPosition δ a C H x j) q

def paperDyadicStep (_C : ModelConstants d) := d * Real.log 2

def paperSpatialExponent (C : ModelConstants d) := (C.smoothness - 1) / d

def paperDegreeSlope (C : ModelConstants d) := paperSpatialExponent C / paperTau C

def paperDegreeReserve (C : ModelConstants d) :=
  (anchoredDimension d C.order + 1 / 2) / paperSpatialExponent C

def paperDyadicTerminalLevel (C : ModelConstants d) (a offset H n) :=
  terminalAllocationLevel (paperDyadicStep C) a offset H (paperDegreeReserve C) n

def paperDyadicApproximationDegree (C : ModelConstants d) (a offset H n j) :=
  actualApproximationDegree (paperDyadicStep C) a offset H (paperDegreeSlope C) n j (paperPolynomialDimension C)

theorem paperDyadicStep_pos (C : ModelConstants d) : 0 < paperDyadicStep C :=
  mul_pos (Nat.cast_pos.mpr C.dimension_pos) (by positivity)

theorem paperSpatialExponent_pos (C : ModelConstants d) (hs : 1 < C.smoothness) :
    0 < paperSpatialExponent C := div_pos (sub_pos.mpr hs) (Nat.cast_pos.mpr C.dimension_pos)

theorem dyadicPilotScale_eq_exp (C : ModelConstants d) (j) :
    dyadicPilotScale d j = Real.exp (paperDyadicStep C * j) := by
  have hl : Real.log (dyadicPilotScale d j) = paperDyadicStep C * j := by
    unfold dyadicPilotScale paperDyadicStep
    rw [Real.log_pow, Real.log_pow]
    ring
  rw [← hl, Real.exp_log (dyadicPilotScale_pos d j)]

theorem dyadic_spatial_weight_eq (C : ModelConstants d) (j) :
    (2 ^ j)⁻¹ ^ (C.smoothness - 1) =
      dyadicPilotScale d j ^ (-paperSpatialExponent C) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (dyadicPilotScale_pos d j), Real.log_inv]
  unfold dyadicPilotScale paperSpatialExponent
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  have hd : d ≠ 0 := (Nat.cast_pos.mpr C.dimension_pos).ne'
  field_simp

theorem exp_negative_nat_eq_pow (τ) (m : ℕ) :
    Real.exp (-m * τ) = Real.exp (-τ) ^ m := by
  rw [← Real.exp_nat_mul]
  simp

/-- U12 for the actual population-bias budget and its actual floored degree
profile, with all scalar identities supplied by the original model constants. -/
theorem eventually_paper_dyadic_bias_budget (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H) (ha : 0 < a) (hH : 0 < H) :
    ∃ B, 0 < B ∧ ∀ᶠ n : ℝ in atTop,
      dyadicPopulationBiasBudget C (paperDyadicTerminalLevel C a offset H n)
        (paperDyadicApproximationDegree C a offset H n) ≤
      B * dyadicPilotScale d (paperDyadicTerminalLevel C a offset H n) ^ (-paperSpatialExponent C) := by
  have hθ := paperSpatialExponent_pos C hs
  have hτ := paperTau_pos C
  have hβ := div_pos hθ hτ
  have hτβ : paperTau C * paperDegreeSlope C = paperSpatialExponent C := by
    unfold paperDegreeSlope
    grind
  have hθγ : paperSpatialExponent C * paperDegreeReserve C =
      anchoredDimension d C.order + 1 / 2 := by
    unfold paperDegreeReserve
    grind
  have eventually_actual_allocation_bias_sum (r q : ℕ) (δ γ β θ τ) (hδ : 0 < δ) (hβ : 0 < β) (hθ : 0 < θ) (hτ : 0 < τ) (hθβ : τ * β = θ) (hθγ : θ * γ = (r : ℝ) + 1 / 2) : ∃ B, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
    ∑ j ∈ Finset.range (terminalAllocationLevel δ a offset H γ x + 1),
      Real.exp (δ * j) ^ (-θ) * (actualApproximationDegree δ a offset H β x j q + 1) ^ r *
        Real.exp (-τ) ^ actualApproximationDegree δ a offset H β x j q ≤
      B * Real.exp (δ * terminalAllocationLevel δ a offset H γ x) ^ (-θ) := by
    use allocationBiasSumConstant r q β θ τ δ,
      (mul_pos (allocationBiasTermConstant_pos r q hβ.le hθ) (by positivity))
    filter_upwards [(allocationWidth_tendsto_atTop ha offset).eventually (eventually_ge_atTop 1),
      eventually_terminal_cell_log_nonneg ha hH offset γ,
      eventually_width_degree_threshold ha hβ offset q] with x hS hLT hdegree
    let J := terminalAllocationLevel δ a offset H γ x
    let S := allocationWidth a offset x
    let ell := Real.log (H * S)
    let T := δ * J - Real.log x
    let u₀ := -Real.log x + ell - S / 2
    have hu := (roundedTerminalDepth_bounds hδ hLT).2
    change T ≤ S - ell - γ * Real.log S at hu
    have hz (j : ℕ) : u₀ + j * δ + S / 2 = allocationLevelPosition δ a offset H x j := by
      grind [allocationLevelPosition]
    have hbound := floored_raw_allocation_bias_sum_bound (Finset.range (J + 1)) r q
      u₀ δ β θ τ S ell T (Real.exp (δ * J)) (fun j => Real.exp (δ * j))
      hδ hβ.le hθ hτ hS hθβ (Real.exp_pos _) (fun j hj => Real.exp_pos _) (by
        intro j hj
        rw [Real.log_exp, Real.log_exp]
        ring) (by
      have he : θ * γ * Real.log S = (r + 1 / 2) * Real.log S := by grind
      nlinarith) (fun j hj => profile_coordinate_order_admissible q hβ.le (by positivity) (by
      linarith))
    grind [actualApproximationDegree]
  obtain ⟨B, hB, hb⟩ := eventually_actual_allocation_bias_sum
    _ _ _
    _ _ _ _
    (paperDyadicStep_pos C) hβ hθ hτ hτβ hθγ
  use 1 + B, by positivity
  filter_upwards [hb] with n hn
  have dyadicPopulationBiasBudget_eq_scalar (J m) : dyadicPopulationBiasBudget C J m =
    Real.exp (paperDyadicStep C * J) ^ (-paperSpatialExponent C) +
    ∑ j ∈ Finset.range (J + 1), Real.exp (paperDyadicStep C * j) ^ (-paperSpatialExponent C) *
      (m j + 1) ^ anchoredDimension d C.order * Real.exp (-paperTau C) ^ m j := by grind [dyadicPopulationBiasBudget, dyadic_spatial_weight_eq, dyadicPilotScale_eq_exp, exp_negative_nat_eq_pow]
  rw [dyadicPopulationBiasBudget_eq_scalar, dyadicPilotScale_eq_exp C]
  exact (add_le_add le_rfl hn).trans_eq (by unfold paperDyadicTerminalLevel; ring)

def sampleBlockIndexEquiv (a b c) :
    (Fin a ⊕ Fin b) ⊕ Fin c ≃ Fin (a + b + c) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def sampleBlockSplitEquiv (d a b c) :
    (Fin (a + b + c) → Observation d) ≃ᵐ
      ((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d) :=
  (MeasurableEquiv.piCongrLeft
    _
    (sampleBlockIndexEquiv a b c).symm).trans
  ((MeasurableEquiv.sumPiEquivProdPi
    fun _ => Observation d).trans
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.sumPiEquivProdPi _)
    (MeasurableEquiv.refl _)))

def initialSampleSplitEquiv (d m r) :
    (Fin (m + r) → Observation d) ≃ᵐ (Fin m → Observation d) × (Fin r → Observation d) :=
  (MeasurableEquiv.piCongrLeft _
    finSumFinEquiv.symm).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => Observation d)

def initialSampleBlock (d m r z) :=
  (initialSampleSplitEquiv d m r z).1

theorem initialSampleBlock_measurePreserving (C θ) (hθ : Admissible C θ) (m r) :
    MeasurePreserving (initialSampleBlock d m r) (sampleLaw θ _) (sampleLaw θ m) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ r
  have hf : MeasurePreserving
      _
      ((sampleLaw θ m).prod (sampleLaw θ r)) _ := measurePreserving_fst
  exact hf.comp ((measurePreserving_sumPiEquivProdPi fun _ : Fin m ⊕ Fin r => observationLaw θ).comp (measurePreserving_piCongrLeft
    (fun _ => observationLaw θ)
    (finSumFinEquiv : Fin m ⊕ Fin r ≃ Fin _).symm))

def sampleBlocksWithRemainder (d a b c r z) :=
  sampleBlockSplitEquiv d a b c (initialSampleBlock d _ r z)

def blockEstimatorWithRemainder {d a b c r }
    (T : ((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d) → ℝ)
    (hmT : Measurable T) : Estimator d (a + b + c + r) :=
  ⟨fun z => T (sampleBlocksWithRemainder d a b c r z),
    hmT.comp ((sampleBlockSplitEquiv d a b c).measurable.comp
      (measurable_fst.comp (initialSampleSplitEquiv d _ r).measurable))⟩

theorem blockEstimatorWithRemainder_risk_eq (C θ) (hθ : Admissible C θ)
    (T : ((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d) → ℝ)
    (hmT) :
    meanSquaredRisk (blockEstimatorWithRemainder (r := r) T hmT) θ =
      ∫⁻ z, ENNReal.ofReal ((T z - θ.variance) ^ 2)
        ∂((sampleLaw θ a).prod (sampleLaw θ b)).prod (sampleLaw θ c) := ((((by
            let := observationLaw_isProbability C θ hθ
            let := sampleLaw_isProbability C θ hθ c
            exact ((measurePreserving_sumPiEquivProdPi
              fun _ : Fin a ⊕ Fin b => observationLaw θ).prod (MeasurePreserving.id (sampleLaw θ c))).comp ((measurePreserving_sumPiEquivProdPi
              fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => observationLaw θ).comp (measurePreserving_piCongrLeft
              (fun _ => observationLaw θ) (sampleBlockIndexEquiv a b c).symm)) : MeasurePreserving (sampleBlockSplitEquiv d a b c) (sampleLaw θ _)
            (((sampleLaw θ a).prod (sampleLaw θ b)).prod (sampleLaw θ c)))).comp
            (by grind [initialSampleBlock_measurePreserving]))).lintegral_comp
    ((hmT.sub measurable_const).pow_const 2).ennreal_ofReal

def threeBlockSize (n) := n / 3

def threeBlockRemainder (n) := n - (threeBlockSize n + threeBlockSize n + threeBlockSize n)

theorem threeBlockTotal (n) :
    n = threeBlockSize n + threeBlockSize n + threeBlockSize n + threeBlockRemainder n := by
  simp [threeBlockSize, threeBlockRemainder]
  omega

theorem threeBlockSize_two_le (hn : 6 ≤ n) : 2 ≤ threeBlockSize n := by
  unfold threeBlockSize
  omega

theorem threeBlockSize_fraction (hn : 6 ≤ n) :
    (1 / 4 : ℝ) * n ≤ threeBlockSize n := by
  have hR : n ≤ 4 * (threeBlockSize n : ℝ) := by exact_mod_cast by unfold threeBlockSize; omega
  linarith

def castEstimator (h : n = m) (T : Estimator d m) := h.symm ▸ T

theorem castEstimator_risk_eq (h : n = m) (T)
    (θ : RegressionParameter d) : meanSquaredRisk (castEstimator h T) θ = meanSquaredRisk T θ := by
  subst m
  rfl

def threeBlockEstimator
    (T : ((Fin _ → Observation d) × (Fin _ → Observation d)) ×
      (Fin (threeBlockSize n) → Observation d) → ℝ) (hmT) :=
  castEstimator (threeBlockTotal n)
    (blockEstimatorWithRemainder T hmT)

theorem threeBlockEstimator_risk_eq (C θ) (hθ : Admissible C θ)
    (T : ((Fin _ → Observation d) × (Fin _ → Observation d)) ×
      (Fin _ → Observation d) → ℝ) (hmT) :
    meanSquaredRisk (threeBlockEstimator T hmT) θ =
      ∫⁻ z, ENNReal.ofReal ((T z - θ.variance) ^ 2)
        ∂((sampleLaw θ _).prod (sampleLaw θ _)).prod
          (sampleLaw θ (threeBlockSize n)) := by
  rw [threeBlockEstimator, castEstimator_risk_eq]
  exact blockEstimatorWithRemainder_risk_eq C θ hθ T hmT

theorem paperPolynomialDimension_eq_anchoredDimension_add_one (C : ModelConstants d) :
    paperPolynomialDimension C = anchoredDimension d C.order + 1 := by
  unfold paperPolynomialDimension anchoredDimension
  rw [anchoredIndex_card]
  have hp : 0 < (d + C.order).choose d := Nat.choose_pos (by omega)
  omega

def paperDyadicTotalDegree (C : ModelConstants d) (a offset H n j) :=
  paperDyadicApproximationDegree C a offset H n j + anchoredDimension d C.order + 1

/-- Eventually the coordinate subtraction has no truncation: the actual total
lift degree is exactly the floor of the quadratic profile at every level. -/
theorem eventually_paper_total_degree_eq_floor (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H) (ha : 0 < a) :
    ∀ᶠ n : ℝ in atTop, ∀ j,
      paperDyadicTotalDegree C a offset H n j =
      Nat.floor (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset H n j)) := by
  have hβ : 0 < paperDegreeSlope C := div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)
  filter_upwards [eventually_width_degree_threshold ha hβ offset (paperPolynomialDimension C),
    (allocationWidth_tendsto_atTop ha offset).eventually (eventually_gt_atTop 0)]
    with n hn hS
  intro j
  have hq : paperPolynomialDimension C ≤ Nat.floor
      (paperDegreeSlope C * quadraticProfile _
        (allocationLevelPosition (paperDyadicStep C) a offset H n j)) :=
    profile_coordinate_order_admissible _ hβ.le hS (by linarith)
  grind [paperDyadicTotalDegree, paperDyadicApproximationDegree, actualApproximationDegree, allocatedApproximationDegree, paperPolynomialDimension_eq_anchoredDimension_add_one]

/-- Every fixed positive sample fraction dominates all actual lift degrees. -/
theorem eventually_paper_total_degree_lt_fraction (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H) (ha : 0 < a) (hH : 0 < H)
     (hε : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      paperDyadicTotalDegree C a offset H n j < ε * n := by
  filter_upwards [(by
    have hβ : 0 ≤ paperDegreeSlope C := (div_pos (paperSpatialExponent_pos C hs) (paperTau_pos C)).le
    have hγ : 0 ≤ paperDegreeReserve C := by
      exact div_nonneg (by positivity) (paperSpatialExponent_pos C hs).le
    filter_upwards [eventually_paper_total_degree_eq_floor C hs a offset H ha, (by
      filter_upwards [(by
        have ht := allocationWidth_div_sqrt_log_limit a offset
        filter_upwards [ht.eventually (lt_mem_nhds (by linarith : a / 2 < a)),
          ht.eventually (gt_mem_nhds (by linarith : a < 2 * a)),
          Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x' hlo hhi hx
        have hp : 0 < Real.sqrt (Real.log x') := by positivity
        exact ⟨hx, ((lt_div_iff₀ hp).1 hlo).le, ((div_lt_iff₀ hp).1 hhi).le⟩ : ∀ᶠ x' : ℝ in atTop, 1 ≤ Real.log x' ∧
        a / 2 * Real.sqrt (Real.log x') ≤ allocationWidth a offset x' ∧
          allocationWidth a offset x' ≤ 2 * a * Real.sqrt (Real.log x')), ((eventually_actual_allocation_level_range (paperDyadicStep_pos C) ha hH hγ offset))] with x' hx hz
      intro j hj
      have hS : 0 < allocationWidth a offset x' :=
        (mul_pos (by positivity) (Real.sqrt_pos.2 (by linarith))).trans_le hx.2.1
      have hQ : 0 ≤ quadraticProfile _ ((allocationLevelPosition (paperDyadicStep C) a offset H) x' j) :=
        (by positivity : 0 ≤ allocationWidth a offset x' / 4).trans (quadraticProfile_lower hS)
      have hf := Nat.floor_le (mul_nonneg hβ hQ)
      have hm := mul_le_mul_of_nonneg_left (quadraticProfile_degree_scale_bound hx.1 (by positivity)
        (by positivity) hx.2.1 hx.2.2 (by grind) (hz j hj).2) hβ
      unfold allocationDegreeCoefficient
      linarith : ∀ᶠ x : ℝ in atTop, ∀ j ∈ (fun x =>
  Finset.range (terminalAllocationLevel (paperDyadicStep C) a offset H (paperDegreeReserve C) x + 1)) x,
      Nat.floor ((paperDegreeSlope C) * quadraticProfile (allocationWidth a offset x) ((allocationLevelPosition (paperDyadicStep C) a offset H) x j)) ≤
        allocationDegreeCoefficient a (paperDegreeSlope C) * Real.log x ^ (3 / 2 : ℝ))] with n he hn
    grind [paperDyadicTerminalLevel] : ∀ᶠ n : ℝ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
    paperDyadicTotalDegree C a offset H n j ≤
      allocationDegreeCoefficient a (paperDegreeSlope C) * Real.log n ^ (3 / 2 : ℝ)),
    eventually_log_power_lt_sample (3 / 2) (allocationDegreeCoefficient a (paperDegreeSlope C)) hε]
    with n hn he
  grind

/-- The actual two-pilot split permits the exact factorial lifts and the
variance denominator Λ=N/2, uniformly over every allocated level. -/
theorem eventually_paper_degree_three_block_guards (C : ModelConstants d)
    (hs : 1 < C.smoothness) (a offset H) (ha : 0 < a) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      paperDyadicTotalDegree C a offset H n j ≤ threeBlockSize n ∧
      0 < (threeBlockSize n : ℝ) / 2 ∧
      threeBlockSize n / 2 ≤
        threeBlockSize n - (paperDyadicTotalDegree C a offset H n j : ℝ) + 1 := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j ≤ paperDyadicTerminalLevel C a offset H n,
      paperDyadicTotalDegree C a offset H n j < (1 / 8 : ℝ) * n :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_paper_total_degree_lt_fraction C hs a offset H ha hH (by norm_num))
  filter_upwards [hb, eventually_ge_atTop _] with n hn h6
  intro j hj
  have hm := threeBlockSize_fraction h6
  have hd := hn j hj
  have hhalf : paperDyadicTotalDegree C a offset H n j ≤ (threeBlockSize n : ℝ) / 2 := by
    linarith
  have hmpos : 0 < (threeBlockSize n : ℝ) := by
    linarith
  refine ⟨?_, by positivity, by linarith⟩
  exact_mod_cast hhalf.trans (by linarith : (threeBlockSize n : ℝ) / 2 ≤ threeBlockSize n)

/-- The variance factorial series, summing `k! x^k` for `1 ≤ k ≤ D`. -/
def factorialSeries (D) (x : ℝ) :=
  ∑ k ∈ Finset.range D, (k + 1).factorial * x ^ (k + 1)

theorem factorialSeries_nonneg (D) (hx : 0 ≤ x) :
    0 ≤ factorialSeries D x := by
  unfold factorialSeries
  positivity

/-- The successive-term ratio is bounded by `1/2` throughout the finite sum. -/
theorem factorial_term_le_geometric {D k : ℕ}
    (hx : 0 ≤ x) (hD : (D : ℝ) * x ≤ 1 / 2) (hk : k < D) :
    (k + 1).factorial * x ^ (k + 1) ≤ x * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hratio : (k + 2 : ℕ) * x ≤ 1 / 2 := by
      have hcast : (k + 2 : ℕ) ≤ (D : ℝ) := by exact_mod_cast by omega
      nlinarith
    have hprev := ih (by omega)
    calc
      _ =
          (k + 2 : ℕ) * x * ((k + 1).factorial * x ^ (k + 1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
      _ ≤ 1 / 2 * (x * (1 / 2) ^ k) :=
        by gcongr
      _ = _ := by ring

/-- The uniform coarse-level estimate in the paper. -/
theorem factorialSeries_coarse_bound {D : ℕ}
    (hx : 0 ≤ x) (hD : (D : ℝ) * x ≤ 1 / 2) :
    factorialSeries D x ≤ 2 * x := by
  calc
    _ ≤ ∑ k ∈ Finset.range D, x * (1 / 2) ^ k := by
      apply Finset.sum_le_sum
      grind [factorial_term_le_geometric]
    _ = _ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
    convert geom_sum_Ico_le_of_lt_one (m := 0) (n := D)
      (by simp) (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num) hx
    _ = _ := mul_comm _ _

/-- Factorials are bounded by the maximal degree to the corresponding power. -/
theorem factorial_cast_le_degree_pow {D k : ℕ} (hk : k ≤ D) :
    k.factorial ≤ (D : ℝ) ^ k := by
  exact_mod_cast (Nat.factorial_le_pow k).trans (by gcongr)

/-- The finite fine-level estimate, prior to replacing `D` by its real upper bound. -/
theorem factorialSeries_fine_bound {D : ℕ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hDx : D * x ≤ Real.exp z)
    (hDz : D * z ≤ B) (hDA : (D : ℝ) ≤ A) :
    factorialSeries D x ≤ A * Real.exp B := by
  unfold factorialSeries
  calc
    _ ≤ ∑ k ∈ Finset.range D, Real.exp B := by
      apply Finset.sum_le_sum
      intro k hk
      have hkD := Finset.mem_range.1 hk
      have hcast : (k + 1 : ℕ) ≤ (D : ℝ) := by exact_mod_cast hkD
      calc
        _ ≤
            (D : ℝ) ^ (k + 1) * x ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (factorial_cast_le_degree_pow hkD) (by positivity)
        _ = _ := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hDx (k + 1)
        _ = _ := (Real.exp_nat_mul z _).symm
        _ ≤ _ := Real.exp_le_exp.2
          (by nlinarith)
    _ = (D : ℝ) * Real.exp B := by simp
    _ ≤ A * Real.exp B := by gcongr

/-- The fixed subtraction in `eq:Udef-S` leaves the quadratic budget reserve. -/
theorem quadratic_allocation_budget {β H t S : ℝ}
    (hβ : 0 < β) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hdef : S = t - (1 + 2 * H / β)) :
    β * S ^ 2 / 4 + H * S ≤ β * t ^ 2 / 4 := by
  have hid : β * t ^ 2 / 4 - (β * S ^ 2 / 4 + H * S) =
      β * (1 + 2 * H / β) ^ 2 / 4 + β * S / 2 := by
    grind
  nlinarith

/-- The budget directly supplies the spatial reserve in `eq:U13-reserve`. -/
theorem allocation_budget_reserve
    (hbudget : β * S ^ 2 / 4 + (η + 2) * S ≤ 2 * varpi * L)
    (hη : 0 ≤ η) (hT : T ≤ S) :
    Real.exp (-2 * varpi * L + η * T) ≤ Real.exp (-β * S ^ 2 / 4 - 2 * S) := by
  apply Real.exp_le_exp.2
  nlinarith

def profileVarianceArgument (C_D S z) := Real.exp z / (C_D * S)

def profileVarianceDegree (β S z) := Nat.floor (β * quadraticProfile S z)

def profileVarianceWeight (C₀ C_D β S z) :=
  factorialSeries (profileVarianceDegree β S z) (profileVarianceArgument C_D S z) *
    max 1 (C₀ / profileVarianceArgument C_D S z)

/-- Both coarse and fine levels obey the same explicit envelope. -/
theorem profileVarianceWeight_uniform_bound
    (hC : 1 ≤ C₀) (hD1 : 1 ≤ C_D) (hDβ : 4 * β ≤ C_D)
    (hβ : 0 ≤ β) (hS : 2 ≤ S) (hz : z ≤ S) :
    profileVarianceWeight C₀ C_D β S z ≤
      2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by
  have hCS1 : 1 ≤ C_D * S := by nlinarith
  have hsq : 1 ≤ C_D ^ 2 * S ^ 2 := by nlinarith
  have hexp : 1 ≤ Real.exp (β * S ^ 2 / 4) := Real.one_le_exp_iff.2 (by positivity)
  have hfactor : 1 ≤ C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by nlinarith
  rcases le_or_gt z 0 with hz0 | hz0
  · apply ((by
    have hS₀ : 0 < S := by linarith
    have hD₀ : 0 < C_D := by linarith
    have hCS := mul_pos hD₀ hS₀
    have hx : 0 < profileVarianceArgument C_D S z := div_pos (Real.exp_pos z) hCS
    have hxC : profileVarianceArgument C_D S z ≤ C₀ := by
      have hx1 : profileVarianceArgument C_D S z ≤ 1 := (div_le_one hCS).2 ((Real.exp_le_one_iff.2 hz0).trans (by nlinarith))
      linarith
    have hs := factorialSeries_coarse_bound hx.le
      ((by
        have hS₀ : 0 < S := by linarith
        have hCS : 0 < C_D * S := mul_pos (by linarith) hS₀
        have hQ : 0 ≤ quadraticProfile S z :=
          (by positivity : 0 ≤ S / 4).trans (quadraticProfile_lower hS₀)
        have hfe := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hβ hQ)) (Real.exp_pos z).le
        have hc := mul_le_mul_of_nonneg_left ((by
          let f := fun x => Real.exp x * quadraticProfile S x
          have hd x : HasDerivAt f
              (Real.exp x * (quadraticProfile S x + 2 * (x - S) / S)) x := by
            convert (Real.hasDerivAt_exp x).mul ((by
              convert (hasDerivAt_const x (S / 4)).add
                (((hasDerivAt_const x S).sub (hasDerivAt_id x)).pow 2 |>.div_const S) using 1
              · rfl
              · simp
                ring : HasDerivAt (quadraticProfile S) (2 * (x - S) / S) x)) using 1
            ring
          have hm : MonotoneOn f (Iic 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
              (fun x hx => (hd x).continuousAt.continuousWithinAt)
              fun x hx => (hd x).differentiableAt.differentiableWithinAt
            intro x hx
            rw [(hd x).deriv]
            have hx0 := by simpa using interior_subset hx
            have hprod : 0 ≤ (S - x) * (S - x - 2) := by
              nlinarith
            have hid : quadraticProfile S x + 2 * (x - S) / S =
                ((S - x) * (S - x - 2) + S ^ 2 / 4) / S := by
              unfold quadraticProfile
              grind
            rw [hid]
            positivity
          have h := hm hz0 (by simp) hz0
          have hzero : f 0 = 5 * S / 4 := by
            unfold f quadraticProfile
            rw [Real.exp_zero, one_mul]
            grind
          linarith : Real.exp z * quadraticProfile S z ≤ 5 * S / 4)) hβ
        have hDm := mul_le_mul_of_nonneg_right hDβ hS₀.le
        unfold profileVarianceDegree profileVarianceArgument
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hCS).2
        linarith : profileVarianceDegree β S z * profileVarianceArgument C_D S z ≤ 1 / 2))
    unfold profileVarianceWeight
    rw [max_eq_right ((le_div_iff₀ hx).2 (by linarith))]
    calc
      _ ≤ 2 * profileVarianceArgument C_D S z * (C₀ / profileVarianceArgument C_D S z) :=
        by gcongr
      _ = _ := by field_simp : profileVarianceWeight C₀ C_D β S z ≤ 2 * C₀)).trans
    nlinarith
  · apply ((by
    have hC₀ : 0 < C₀ := by linarith
    have hS₀ : 0 < S := by linarith
    have hD₀ : 0 < C_D := by linarith
    have hCS := mul_pos hD₀ hS₀
    have hCS1 : 1 ≤ C_D * S := by nlinarith
    have hx := div_pos (Real.exp_pos z) hCS
    obtain ⟨hdeg, hprod⟩ := (by
      have hQ : 0 ≤ quadraticProfile S z :=
        (by positivity : 0 ≤ S / 4).trans (quadraticProfile_lower hS₀)
      have hf := Nat.floor_le (mul_nonneg hβ hQ)
      have hu := mul_le_mul_of_nonneg_left ((by
        have hs : (S - z) ^ 2 ≤ S ^ 2 := by
          nlinarith
        unfold quadraticProfile
        have hd := (div_le_div_iff_of_pos_right hS₀).mpr hs
        have he : S ^ 2 / S = S := by field_simp
        linarith : quadraticProfile S z ≤ 5 * S / 4)) hβ
      have hv := mul_le_mul_of_nonneg_left ((by
        have h : S ^ 2 / 4 - z * quadraticProfile S z =
          (S - z) * (2 * z - S) ^ 2 / (4 * S) := by
          unfold quadraticProfile
          grind
        have hn : 0 ≤ (S - z) * (2 * z - S) ^ 2 / (4 * S) := by
          positivity
        linarith : z * quadraticProfile S z ≤ S ^ 2 / 4)) hβ
      unfold profileVarianceDegree
      constructor
      all_goals nlinarith : profileVarianceDegree β S z ≤ C_D * S ∧
      profileVarianceDegree β S z * z ≤ β * S ^ 2 / 4)
    have he : C_D * S * profileVarianceArgument C_D S z = Real.exp z := by
      grind [profileVarianceArgument]
    have hweight : max 1 (C₀ / profileVarianceArgument C_D S z) ≤ C₀ * C_D * S := by
      apply max_le
      · nlinarith
      · apply (div_le_iff₀ hx).2
        have hm := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.2 hz0.le) hC₀.le
        calc
          C₀ ≤ C₀ * Real.exp z := by simpa using hm
          _ = (C₀ * C_D * S) * profileVarianceArgument C_D S z := by rw [← he]; ring
    have factorialSeries_fine_weighted : factorialSeries (profileVarianceDegree β S z) (Real.exp z / (C_D * S)) * (max 1 (C₀ / profileVarianceArgument C_D S z)) ≤
      C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4) := by
      have h := mul_le_mul ((by
        apply factorialSeries_fine_bound (div_nonneg (by positivity) hCS.le) hz0.le _ hprod hdeg
        have hd := mul_le_mul_of_nonneg_right hdeg (div_nonneg (Real.exp_pos z).le hCS.le)
        have he : C_D * S * (Real.exp z / (C_D * S)) = Real.exp z := by
          grind
        linarith : factorialSeries (profileVarianceDegree β S z) (Real.exp z / (C_D * S)) ≤
        C_D * S * Real.exp (β * S ^ 2 / 4))) hweight (by positivity) (by positivity)
      linarith
    exact factorialSeries_fine_weighted : profileVarianceWeight C₀ C_D β S z ≤
    C₀ * C_D ^ 2 * S ^ 2 * Real.exp (β * S ^ 2 / 4))).trans
    nlinarith

/-- In the explicit candidate allocation, the normalized variance argument is exactly `C₀ K_j/n`. -/
theorem actual_profileVarianceArgument_eq_cell_fraction (j)
    (hC : 0 < C₀) (hD : 0 < C_D) (hx : 0 < x) (hS : 0 < allocationWidth a C x) :
    profileVarianceArgument C_D (allocationWidth a C x)
      (allocationLevelPosition δ a C (C₀ * C_D) x j) = C₀ * Real.exp (δ * j) / x := by
  unfold profileVarianceArgument allocationLevelPosition
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hx,
    Real.exp_log (by positivity)]
  field_simp

/-- The paper's maximum weighted factorial variance, over all explicit candidate levels. -/
def actualVarianceMaximum (δ a C C₀ C_D γ β x) :=
  (Finset.range (terminalAllocationLevel δ a C (C₀ * C_D) γ x + 1)).sup'
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun j =>
      profileVarianceWeight C₀ C_D β (allocationWidth a C x)
        (allocationLevelPosition δ a C (C₀ * C_D) x j)

theorem actualVarianceMaximum_nonneg
    (hD : 0 < C_D) (hS : 0 < allocationWidth a C x) :
    0 ≤ actualVarianceMaximum δ a C C₀ C_D γ β x := by
  have hw : 0 ≤ profileVarianceWeight C₀ C_D β (allocationWidth a C x)
      (allocationLevelPosition δ a C (C₀ * C_D) x 0) := by
    apply mul_nonneg
    · apply factorialSeries_nonneg
      unfold profileVarianceArgument
      positivity
    simp
  apply hw.trans
  exact Finset.le_sup'
     (fun j => profileVarianceWeight C₀ C_D β _
      (allocationLevelPosition δ a C _ x j)) (by simp)

/-- The scalar spatial reserve multiplied by the actual maximum factorial variance. -/
def actualAllocationVarianceRatio (δ a C C₀ C_D γ β η varpi x) :=
  Real.exp (-2 * varpi * Real.log x + η *
    roundedTerminalDepth δ (Real.log x) (candidateTerminalDepth a C (C₀ * C_D) γ x)) *
      actualVarianceMaximum δ a C C₀ C_D γ β x

/-- Consequently `W≤1` eventually follows for this actual scalar allocation, rather than being assumed. -/
theorem actualAllocationVarianceRatio_tends_zero
    (hδ : 0 < δ) (ha : 0 < a) (hC : 1 ≤ C₀) (hD1 : 1 ≤ C_D)
    (hDβ : 4 * β ≤ C_D) (hβ : 0 < β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (C) (hshift : C = 1 + 2 * (η + 2) / β) (hcoef : β * a ^ 2 / 4 = 2 * varpi) :
    Tendsto (actualAllocationVarianceRatio δ a C C₀ C_D γ β η varpi) atTop (𝓝 0) := by
  have hb : ∀ᶠ x : ℝ in atTop, 0 ≤ actualAllocationVarianceRatio δ a C C₀ C_D γ β η varpi x ∧
    actualAllocationVarianceRatio δ a C C₀ C_D γ β η varpi x ≤
      2 * C₀ * C_D ^ 2 * (allocationWidth a C x) ^ 2 * Real.exp (-2 * allocationWidth a C x) := by
    have hH : 0 < C₀ * C_D := by positivity
    have hD : 0 < C_D := by linarith
    have hw := allocationWidth_tendsto_atTop ha C
    filter_upwards [hw.eventually (eventually_ge_atTop 2),
      (hw.const_mul_atTop hH).eventually (eventually_ge_atTop (1 : ℝ)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ)),
      eventually_terminal_cell_log_nonneg ha hH C γ,
      (by
        have hH : 0 < C₀ * C_D := by positivity
        filter_upwards [(allocationWidth_tendsto_atTop ha C).eventually (eventually_ge_atTop 2),
          eventually_actual_allocation_level_range hδ ha hH hγ C] with x hx hz
        apply Finset.sup'_le
        grind [profileVarianceWeight_uniform_bound] : ∀ᶠ x : ℝ in atTop,
        actualVarianceMaximum δ a C C₀ C_D γ β x ≤
          2 * C₀ * C_D ^ 2 * allocationWidth a C x ^ 2 *
            Real.exp (β * allocationWidth a C x ^ 2 / 4))]
      with x hS hHS hL hLT hmax
    have hS₀ : 0 < allocationWidth a C x := by linarith
    have hn : 0 ≤ actualVarianceMaximum δ a C C₀ C_D γ β x :=
      by grind [actualVarianceMaximum_nonneg]
    have hdef : allocationWidth a C x =
        a * Real.sqrt (Real.log x) - (1 + 2 * (η + 2) / β) := by unfold allocationWidth; linarith
    have hbudget := quadratic_allocation_budget hβ (by positivity) hS₀.le hdef
    have hbase : β * (a * Real.sqrt (Real.log x)) ^ 2 / 4 = 2 * varpi * Real.log x := by
      grind
    rw [hbase] at hbudget
    have hr :=
      allocation_budget_reserve
        hbudget hη (((roundedTerminalDepth_bounds hδ hLT).2).trans (by
      unfold candidateTerminalDepth
      have hell := Real.log_nonneg hHS
      have hlogS : 0 ≤ Real.log (allocationWidth a C x) := Real.log_nonneg (by linarith)
      linarith [mul_nonneg hγ hlogS]))
    constructor
    · unfold actualAllocationVarianceRatio
      positivity
    · unfold actualAllocationVarianceRatio
      calc
        _ ≤ Real.exp (-β * allocationWidth a C x ^ 2 / 4 - 2 * allocationWidth a C x) *
            (2 * C₀ * C_D ^ 2 * allocationWidth a C x ^ 2 *
              Real.exp _) :=
          by gcongr
        _ = 2 * C₀ * C_D ^ 2 * allocationWidth a C x ^ 2 *
            (Real.exp _ *
              Real.exp (β * allocationWidth a C x ^ 2 / 4)) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          ring
  apply squeeze_zero' (hb.mono (by grind)) (hb.mono fun x hx => hx.2)
  exact ((by
    convert (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 2 (by norm_num)).const_mul
      (2 * C₀ * C_D ^ 2) using 1 <;> simp [mul_assoc] : Tendsto (fun S => 2 * C₀ * C_D ^ 2 * S ^ 2 * Real.exp (-2 * S))
    atTop (𝓝 0))).comp (allocationWidth_tendsto_atTop ha C)

def paperPilotMomentFactor (C : ModelConstants d) (A) :=
  A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
    preconditionedPilotMomentConstant C C.order)

theorem paperPilotMomentFactor_nonneg (C : ModelConstants d) (A) :
    0 ≤ paperPilotMomentFactor C A := mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)

theorem factorialSeries_mono_argument (D) (hx : 0 ≤ x) (hxy : x ≤ y) :
    factorialSeries D x ≤ factorialSeries D y := by
  unfold factorialSeries
  gcongr

/-- Exact total degree and original normalization give a levelwise domination
by the already-proved scalar variance profile. -/
theorem paper_pilot_series_weight_le_profile (C : ModelConstants d) (A a offset)
     (hn : 0 < n) (hΛ : n / 12 ≤ Λ) (hΛn : Λ ≤ n)
    (hC : 0 < C₀) (hD : 0 < C_D) (hS : 0 < allocationWidth a offset n)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) (j)
    (hdegree : paperDyadicTotalDegree C a offset (C₀ * C_D) n j =
      Nat.floor (paperDegreeSlope C * quadraticProfile (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) n j))) :
    dyadicPilotSeries C A Λ j (paperDyadicApproximationDegree C a offset (C₀ * C_D) n j) *
        max 1 (Λ / dyadicPilotScale d j) ≤
      profileVarianceWeight C₀ C_D (paperDegreeSlope C) (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) n j) := by
  have dyadicPilotSeries_eq_factorialSeries (m) : dyadicPilotSeries C A Λ j m = factorialSeries (m + anchoredDimension d C.order + 1)
    (paperPilotMomentFactor C A * dyadicPilotScale d j / Λ) := by
    unfold dyadicPilotSeries factorialSeries paperPilotMomentFactor
    simpa only [mul_assoc] using Fin.sum_univ_eq_sum_range (fun k =>
      (k + 1).factorial *
        (A ^ 2 * (Fintype.card _ *
          preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (k + 1))
      _
  rw [(by grind [profileVarianceWeight, actual_profileVarianceArgument_eq_cell_fraction] : profileVarianceWeight C₀ C_D (paperDegreeSlope C) (allocationWidth a offset n)
    (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) n j) =
      factorialSeries (profileVarianceDegree (paperDegreeSlope C) (allocationWidth a offset n)
        (allocationLevelPosition (paperDyadicStep C) a offset (C₀ * C_D) n j))
        (C₀ * Real.exp ((paperDyadicStep C) * j) / n) * max 1 (n / Real.exp ((paperDyadicStep C) * j))), ← dyadicPilotScale_eq_exp C, dyadicPilotSeries_eq_factorialSeries]
  have hΛpos : 0 < Λ := by linarith
  have hseries := factorialSeries_mono_argument
    (paperDyadicTotalDegree C a offset (C₀ * C_D) n j) (div_nonneg (mul_nonneg (paperPilotMomentFactor_nonneg C A) (dyadicPilotScale_pos _ _).le) hΛpos.le)
    ((by
      have hp := paperPilotMomentFactor_nonneg C A
      have hk := (dyadicPilotScale_pos d j).le
      have hCpos : 0 ≤ C₀ := by linarith
      apply (div_le_div_iff₀ (by linarith) hn).mpr
      have hm := mul_le_mul_of_nonneg_right hcoef hk
      have hnΛ := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hCpos hk)
      nlinarith : paperPilotMomentFactor C A * dyadicPilotScale d j / Λ ≤ C₀ * dyadicPilotScale d j / n))
  rw [hdegree] at hseries
  change factorialSeries (paperDyadicTotalDegree C a offset _ n j) _ * _ ≤ _
  exact hdegree ▸ mul_le_mul hseries (max_le_max le_rfl (div_le_div_of_nonneg_right hΛn (dyadicPilotScale_pos _ _).le))
    (by positivity) (factorialSeries_nonneg _
      (div_nonneg (mul_nonneg hC.le (dyadicPilotScale_pos _ _).le) hn.le))

/-- Uniform comparison of the actual maximum series on the actual three-block
pilot sample with the scalar maximum at H=C₀ C_D. -/
theorem eventually_paper_dyadic_series_envelope_le (C : ModelConstants d)
    (hs : 1 < C.smoothness) (A a offset C₀ C_D)
    (ha : 0 < a) (hC : 0 < C₀) (hD : 0 < C_D)
    (hcoef : 12 * paperPilotMomentFactor C A ≤ C₀) :
    ∀ᶠ n : ℕ in atTop,
      dyadicSeriesEnvelope C A (threeBlockSize n / 2)
        (paperDyadicTerminalLevel C a offset (C₀ * C_D) n)
        (paperDyadicApproximationDegree C a offset (C₀ * C_D) n) ≤
      actualVarianceMaximum (paperDyadicStep C) a offset C₀ C_D (paperDegreeReserve C) (paperDegreeSlope C) n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_paper_total_degree_eq_floor C hs a offset (C₀ * C_D) ha), tendsto_natCast_atTop_atTop.eventually
      ((allocationWidth_tendsto_atTop ha offset).eventually (eventually_gt_atTop 0)), eventually_ge_atTop 6] with n hd hS h6
  apply Finset.sup'_le
  intro j _
  apply (paper_pilot_series_weight_le_profile C A a offset (by positivity) (by linarith [threeBlockSize_fraction h6]) (by
    have hm : threeBlockSize n ≤ n := by unfold threeBlockSize; omega
    have hmR : (threeBlockSize n : ℝ) ≤ n := by gcongr
    linarith) hC hD hS hcoef j.val (hd j.val)).trans
  exact Finset.le_sup'
     (fun i => profileVarianceWeight C₀ C_D _ _
      _) (Finset.mem_range.mpr j.isLt)

end NearlyMinimax

namespace NearlyMinimax.PilotFluctuation
section
variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem three_square_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - c), sq_nonneg (b - c)]
end

end NearlyMinimax.PilotFluctuation

namespace NearlyMinimax.PilotFields
section
variable {Ω W H : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

theorem toLp_norm_sq {f : W → H} (hf : MemLp f 2 M) :
    ‖hf.toLp f‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂M := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with w hw
  simp_all

theorem inner_integrable {f g : W → H} (hf : MemLp f 2 M) (hg : MemLp g 2 M) :
    Integrable (fun w => ⟪f w, g w⟫) M := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hfw hgw
  grind

def test (η : Ω → W → H) (v : W → H) (x) :=
  ∫ w, ⟪η x w, v w⟫ ∂M

theorem memLp_sections {η : Ω → W → H}
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M)) :
    ∀ᵐ x ∂μ, MemLp (η x) 2 M := by
  filter_upwards [hη.aestronglyMeasurable.prodMk_left,
    hη.norm.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

theorem test_aestronglyMeasurable
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    {v : W → H} (hv : MemLp v 2 M) :
    AEStronglyMeasurable (test (M := M) η v) μ := by
  have hm : AEStronglyMeasurable
      (fun z : Ω × W => ⟪η z.1 z.2, v z.2⟫) _ :=
    hη.aestronglyMeasurable.inner hv.aestronglyMeasurable.comp_snd
  exact hm.integral_prod_right'

theorem test_sq_integrable
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    {v : W → H} (hv : MemLp v 2 M) :
    Integrable (fun x => test (M := M) η v x ^ 2) μ := by
  apply (hη.norm.integrable_sq.integral_prod_left.mul_const
    (∫ w, ‖v w‖ ^ 2 ∂M)).mono' ((test_aestronglyMeasurable hη hv).pow 2)
  filter_upwards [memLp_sections hη] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have inner_integral_sq_le : (∫ w, ⟪(η x) w, v w⟫ ∂M) ^ 2 ≤
    (∫ w, ‖(η x) w‖ ^ 2 ∂M) * ∫ w, ‖v w‖ ^ 2 ∂M := by
    rw [← (by
      apply integral_congr_ae
      filter_upwards [hx.coeFn_toLp, hv.coeFn_toLp] with w hfw hgw
      grind : ⟪hx.toLp (η x), hv.toLp v⟫ = ∫ w, ⟪(η x) w, v w⟫ ∂M), ← toLp_norm_sq hx, ← toLp_norm_sq hv]
    calc
      _ ≤ _ := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_real_inner_le_norm _ _) 2
      _ = _ := by ring
  exact inner_integral_sq_le

theorem test_memLp_two
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    {v : W → H} (hv : MemLp v 2 M) :
    MemLp (test (M := M) η v) 2 μ :=
  (memLp_two_iff_integrable_sq (test_aestronglyMeasurable hη hv)).2
    (test_sq_integrable hη hv)

/-- Pointwise mean centering implies centering against every deterministic
L² test, with the Fubini integrability obligation proved. -/
theorem test_mean_zero [CompleteSpace H]
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hcenter : ∀ᵐ w ∂M, ∫ x, η x w ∂μ = 0)
    {v : W → H} (hv : MemLp v 2 M) :
    ∫ x, test (M := M) η v x ∂μ = 0 := by
  have hcomp : MemLp (fun z => v z.2) 2 (μ.prod M) :=
    hv.comp_measurePreserving measurePreserving_snd
  have hi := inner_integrable hη hcomp
  change ∫ x, ∫ w, ⟪η x w, v w⟫ ∂M ∂μ = 0
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hcenter, hη.aestronglyMeasurable.prodMk_right,
    hη.norm.integrable_sq.prod_left_ae] with w hw hm hisq
  calc
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => real_inner_comm _ _
    _ = ⟪v w, ∫ x, η x w ∂μ⟫ := integral_inner (((memLp_two_iff_integrable_sq_norm hm).2 hisq).integrable (by norm_num)) _
    _ = 0 := by simp_all

section OperatorField
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

def bilinear (η : Ω → W → H) (B : W → H →L[ℝ] H) (z : Ω × Ω) :=
  ∫ w, ⟪η z.1 w, B w (η z.2 w)⟫ ∂M

theorem bilinear_measurable
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hmB : Measurable fun z : W × H => B z.1 z.2) :
    Measurable (bilinear (M := M) η B) := by
  have hm : Measurable fun z : (Ω × Ω) × W =>
      ⟪η z.1.1 z.2, B z.2 (η z.1.2 z.2)⟫ := by
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem operatorField_memLp {B : W → H →L[ℝ] H}
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hbound : ∀ w, ‖B w‖ ≤ C)
     (hmf : Measurable f) (hf : MemLp f 2 M) :
    MemLp (fun w => B w (f w)) 2 M := by
  apply hf.of_le_mul
    (hmB.comp (measurable_id.prodMk hmf)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun w =>
    ((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _))

theorem operatorField_energy_le {B : W → H →L[ℝ] H}
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hbound : ∀ w, ‖B w‖ ≤ C)
     (hmf : Measurable f) (hf : MemLp f 2 M) :
    ∫ w, ‖B w (f w)‖ ^ 2 ∂M ≤ C ^ 2 * ∫ w, ‖f w‖ ^ 2 ∂M := by
  rw [← integral_const_mul]
  apply integral_mono (operatorField_memLp hmB hbound hmf hf).norm.integrable_sq
    (hf.norm.integrable_sq.const_mul _)
  intro w
  calc
    _ ≤ _ :=
      pow_le_pow_left₀ (norm_nonneg _)
        (((B w).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbound w) (norm_nonneg _))) 2
    _ = _ := by ring

theorem bilinear_section_energy_le
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
     (hy : MemLp (η y) 2 M) :
    ∫ x, bilinear (M := M) η B (x, y) ^ 2 ∂μ ≤
      lam * C ^ 2 * ∫ w, ‖η y w‖ ^ 2 ∂M := by
  have hm : Measurable (η y) := by fun_prop
  have hb := (htest _ (operatorField_memLp hmB hbound hm hy)).trans
    (mul_le_mul_of_nonneg_left (operatorField_energy_le hmB hC hbound hm hy) hlam)
  grind [test, bilinear]

theorem bilinear_sq_integrable
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    Integrable (fun z => bilinear (M := M) η B z ^ 2) (μ.prod μ) := by
  have hmZ : AEStronglyMeasurable
      (fun z => bilinear η B z ^ 2) (μ.prod μ) :=
    (bilinear_measurable (M := M) hmη hmB).aestronglyMeasurable.pow 2
  apply (integrable_prod_iff' hmZ).2
  constructor
  · filter_upwards [memLp_sections hη] with y hy
    exact test_sq_integrable hη (operatorField_memLp hmB hbound (by fun_prop) hy)
  · apply (hη.norm.integrable_sq.integral_prod_left.const_mul (lam * C ^ 2)).mono' hmZ.norm.prod_swap.integral_prod_right'
    filter_upwards [memLp_sections hη] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa using bilinear_section_energy_le hmη hmB hC hlam hbound htest hy

theorem bilinear_memLp_two
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M) :
    MemLp (bilinear (M := M) η B) 2 (μ.prod μ) :=
  (memLp_two_iff_integrable_sq
    (bilinear_measurable hmη hmB).aestronglyMeasurable).2
    (bilinear_sq_integrable hmη hη hmB hC hlam hbound htest)

def fluctuation (η B)
    (v₁ v₂ : W → H) (z : Ω × Ω) :=
  test (M := M) η v₁ z.1 + test (M := M) η v₂ z.2 + bilinear (M := M) η B z

theorem fluctuation_memLp_two
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
     (hv₁ : MemLp v₁ 2 M) (hv₂ : MemLp v₂ 2 M) :
    MemLp (fluctuation (M := M) η B v₁ v₂) 2 (μ.prod μ) := (((test_memLp_two hη hv₁).comp_measurePreserving measurePreserving_fst).add ((test_memLp_two hη hv₂).comp_measurePreserving measurePreserving_snd)).add (by grind [bilinear_memLp_two])

theorem fluctuation_energy_le
    (hmη : Measurable fun z : Ω × W => η z.1 z.2)
    (hη : MemLp (fun z => η z.1 z.2) 2 (μ.prod M))
    (hmB : Measurable fun z : W × H => B z.1 z.2)
     (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ C)
    (htest : ∀ v, MemLp v 2 M →
      ∫ x, test (M := M) η v x ^ 2 ∂μ ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
     (hv₁ : MemLp v₁ 2 M) (hv₂ : MemLp v₂ 2 M) :
    ∫ z, fluctuation (M := M) η B v₁ v₂ z ^ 2 ∂μ.prod μ ≤
      3 * lam * (∫ w, ‖v₁ w‖ ^ 2 ∂M + ∫ w, ‖v₂ w‖ ^ 2 ∂M +
        C ^ 2 * ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  have h₁ := (test_sq_integrable hη hv₁).comp_fst μ
  have h₂ := (test_sq_integrable hη hv₂).comp_snd μ
  have h₃ := bilinear_sq_integrable hmη hη hmB hC hlam hbound htest
  calc
    _ ≤ _ := integral_mono
        (fluctuation_memLp_two hmη hη hmB hC hlam hbound htest hv₁ hv₂).integrable_sq
        (by fun_prop)
        fun _ => PilotFluctuation.three_square_le _ _ _
    _ = 3 * (∫ x, test (M := M) η v₁ x ^ 2 ∂μ +
        ∫ x, test (M := M) η v₂ x ^ 2 ∂μ +
        ∫ z, bilinear (M := M) η B z ^ 2 ∂μ.prod μ) := by
      have ha := integral_add (h₁.add h₂) h₃
      have hb := integral_add h₁ h₂
      simp at ha hb
      rw [integral_const_mul, ha, hb,
        integral_fun_fst fun x => test η v₁ x ^ 2,
        integral_fun_snd fun x => test η v₂ x ^ 2]
      simp
    _ ≤ 3 * (lam * ∫ w, ‖v₁ w‖ ^ 2 ∂M + lam * ∫ w, ‖v₂ w‖ ^ 2 ∂M +
        lam * C ^ 2 * ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
      gcongr
      · grind
      · grind
      · have hZ := bilinear_sq_integrable hmη hη hmB hC hlam hbound htest
        rw [integral_prod_symm _ hZ]
        calc
          _ ≤ _ := by
            apply integral_mono_ae hZ.integral_prod_right
              (hη.norm.integrable_sq.integral_prod_left.const_mul _)
            filter_upwards [memLp_sections hη] with y hy
            exact bilinear_section_energy_le hmη hmB hC hlam hbound htest hy
          _ = _ := by
            rw [integral_const_mul, integral_prod _ hη.norm.integrable_sq]
    _ = _ := by ring

end OperatorField
end

end NearlyMinimax.PilotFields
