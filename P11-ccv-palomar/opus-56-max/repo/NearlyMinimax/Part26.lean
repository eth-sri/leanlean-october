module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part13
public import NearlyMinimax.Part15
public import NearlyMinimax.Part18
public import NearlyMinimax.Part22
public import NearlyMinimax.Part23
public import NearlyMinimax.Part24
public import NearlyMinimax.Part25

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax

def matchedCardinalTargetCutoff (d j : ℕ) (N μ) := max 1 (N*(μ*(1+Real.log N))^((j : ℝ)/d))

def cardinalInterpolationFactorialConstant (d B a Csharp) :=
  cardinalInterpolationEnergyPrefactor d a *
    defectTailConstant Csharp (cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)*2^2)

def cardinalTaylorFactorialConstant (d q B C a ρ Csharp) :=
  cardinalTaylorEnergyPrefactor d q C a ρ * defectTailConstant Csharp
    (cardinalSpatialGeometricBase B ((100*d)^2*16*spatialScaleIntegralConstant d)*2^(4*q+6))

theorem finite_cardinal_taylor_budget_le (hbd : 0 ≤ bd) (hB : bd ≤ B)
    (d q J C a ρ η Csharp) (hCs : 0 ≤ Csharp)
     (hN : 0 < N) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) (hsmall : η^(4*q)*N^d ≤ 1) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp*μ) (2+j) *
      cardinalTaylorSpatialComponent d (2+j) q bd C a ρ η ≤
      cardinalTaylorFactorialConstant d q B C a ρ Csharp * η^4*N^(-(d : ℝ))*μ^2 := by
  let P := cardinalTaylorEnergyPrefactor d q C a ρ * η^4*N^(-(d : ℝ))
  have hP : 0 ≤ P := by unfold P cardinalTaylorEnergyPrefactor; positivity
  have cardinalTaylorSpatialComponent_allocated_le (n) : cardinalTaylorSpatialComponent d n q bd C a ρ η ≤
    cardinalTaylorEnergyPrefactor d q C a ρ *
      cardinalSpatialGeometricBase B ((100*d)^2*16*spatialScaleIntegralConstant d)^n *
        n^(4*q+6)*η^4*N^(-(d : ℝ)) := by
    have hi : η ^ (4 * q + 4) ≤ η ^ 4 / N ^ d := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa [pow_add, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ η ^ 4)
    have hA : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ := by unfold cardinalTaylorEnergyPrefactor; positivity
    have hBase := cardinalSpatialGeometricBase_nonneg B ((100*d)^2*16*spatialScaleIntegralConstant d)
    apply ((by
      have hκ : 0 ≤ (100*d)^2*16*spatialScaleIntegralConstant d := by
        unfold spatialScaleIntegralConstant
        positivity
      have hp := cardinal_monomial_geometric_le hbd hB hκ n
      have hA : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ := by unfold cardinalTaylorEnergyPrefactor; positivity
      have hη : 0 ≤ η^(4*q+4) := by rw [show 4*q+4 = 2*(2*q+2) by omega, pow_mul]; positivity
      convert mul_le_mul_of_nonneg_right hp
        (by positivity : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ*n^(4*q+6)*η^(4*q+4)) using 1 <;> dsimp [cardinalTaylorSpatialComponent, cardinalRawTaylorCoefficient, cardinalTaylorEnergyPrefactor]
      all_goals ring : cardinalTaylorSpatialComponent d n q bd C a ρ η ≤
      cardinalTaylorEnergyPrefactor d q C a ρ *
        cardinalSpatialGeometricBase B ((100*d)^2*16*spatialScaleIntegralConstant d)^n *
          n^(4*q+6)*η^(4*q+4))).trans
    apply (mul_le_mul_of_nonneg_left hi
      (by positivity : 0 ≤ cardinalTaylorEnergyPrefactor d q C a ρ *
        cardinalSpatialGeometricBase B _^n*n^(4*q+6))).trans_eq
    rw [Real.rpow_neg hN.le, Real.rpow_natCast]
    ring
  exact (finite_taylor_count_energy_tail_le hP hCs
    (cardinalSpatialGeometricBase_nonneg B _) hμ hμ1 (4*q+6) J
    (fun n => cardinalTaylorSpatialComponent d n q bd C a ρ η)
    fun j _ => (cardinalTaylorSpatialComponent_allocated_le _).trans_eq
      (by ring)).trans_eq (by grind [cardinalTaylorFactorialConstant])

section
attribute [local instance] Classical.propDecidable
theorem highWindowLabels_card [NeZero k] :
    Fintype.card (HighWindowLabels d k) = k ^ d := by
  simp

theorem high_design_factorial_parameter {d k n : ℕ} [NeZero k]
    (Csharp mu) (hmu : mu = n / (k : ℝ) ^ d) :
    n * Csharp * (2 / k) ^ d =
      Csharp * 2 ^ d * mu := by
  rw [hmu]
  ring

end

theorem finite_refined_sum_le_start_two (D) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ j ∈ Finset.range (D-2), f (3+j) ≤
      ∑ j ∈ Finset.range (D-1), f (2+j) := by
  apply Finset.sum_le_sum_of_injOn fun j => j+1
  · simp
  all_goals grind

theorem finite_refined_gated_sum_le_tail (D M) (f : ℕ → ℝ)
    (hf : ∀ r, 0 ≤ f r) :
    (∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0) ≤
      ∑ j ∈ Finset.range (D-M), f (M+1+j) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn fun j => 3+j-(M+1)
  · intro i hi j hj hij
    grind
  all_goals grind

theorem finite_refined_sum_eq_start_four (D) (hD : 3 ≤ D)
    (f : ℕ → ℝ) (hf3 : f 3 = 0) :
    ∑ j ∈ Finset.range (D-2), f (3+j) =
      ∑ j ∈ Finset.range (D-3), f (4+j) := by
  rw [show D-2=D-3+1 by omega, Finset.sum_range_succ']
  grind

theorem finite_count_energy_from_blocks (hx : 0 ≤ x) (n D) (hD : 2 ≤ D)
    (e : ℕ → ℝ) (he : ∀ r, 0 ≤ e r) (he0 : e 0 = 0) (he1 : e 1 = 0)
    (E2 Eref Etail)
    (h2 : poissonCountWeight x 2 * e 2 ≤ E2)
    (href : ∑ r ∈ Finset.range (D-2), poissonCountWeight x (3+r) * e (3+r) ≤ Eref)
    (htail : ∑ r ∈ Finset.range (n+1), poissonCountWeight x (D+1+r) * e (D+1+r) ≤ Etail) :
    ∑ r ∈ Finset.range (n+1), poissonCountWeight x r * e r ≤ E2+Eref+Etail := by
  have hf r :=
    mul_nonneg (poissonCountWeight_nonneg hx r) (he r)
  calc
    _ ≤ ∑ r ∈ Finset.range (D+1+(n+1)), poissonCountWeight x r * e r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (by simp)
      grind
    _ = _ := by
      rw [Finset.sum_range_add]
    _ ≤ _ := add_le_add (by
    have hlen : D+1 = 3+(D-2) := by omega
    rw [hlen, Finset.sum_range_add]
    have hthree : ∑ r ∈ Finset.range 3, poissonCountWeight x r * e r =
        poissonCountWeight x 2 * e 2 := by
      simp [Finset.sum_range_succ, he0, he1]
    linarith) htail

def finePairSpatialEnergyPrefactor (d q ad bd C a ρ) :=
  |finePairDensityPrefactor ad bd|^2 * finePairResponseActionBudget d q C a ρ ^ 2 *
    Real.exp (4*exteriorTau ((ad+bd)/(bd-ad)))

theorem finePairSpatialEnergyPrefactor_nonneg (d q ad bd C a ρ) :
    0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a ρ := by
  unfold finePairSpatialEnergyPrefactor
  positivity

theorem finePairResponseCoefficient_square_le (d n M q ad bd C a ρ η)
    (haD : 0 < ad) (hab : ad < bd) :
    (finePairDensityCoefficientBudget ad bd M n *
      (finePairResponseActionBudget d q C a ρ * n^2 * η^2))^2 ≤
      finePairSpatialEnergyPrefactor d q ad bd C a ρ * (bd^2)^n * n^4 * η^4 *
        Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) := by
  let tau := exteriorTau ((ad+bd)/(bd-ad))
  have hc : Real.cosh ((M+2 : ℕ)*tau) ≤ Real.exp ((M+2 : ℕ)*tau) := by
    rw [← exterior_rule_variation ad bd haD hab _ (by omega)]
    exact exterior_rule_variation_le_exp ad bd haD hab _ (by omega)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hc
  calc
    _ = _ := by
      unfold finePairDensityCoefficientBudget
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsq
    (sq_nonneg (|finePairDensityPrefactor ad bd| *bd^n*
      (finePairResponseActionBudget d q C a ρ*n^2*η^2))))
    _ = _ := by
      rw [← Real.exp_nat_mul]
      rw [Nat.cast_add, Nat.cast_ofNat]
      have he : 2*((M+2)*tau) = 4*tau + 2*tau*M := by ring
      rw [he, Real.exp_add]
      unfold finePairSpatialEnergyPrefactor
      ring

def finePairFieldGeometricBase (d bd) :=
  1 + bd^2 * fineFieldSubsetEnergyBase d

theorem finePairFieldGeometricBase_nonneg (d bd) :
    0 ≤ finePairFieldGeometricBase d bd := by
  unfold finePairFieldGeometricBase fineFieldSubsetEnergyBase
  positivity

theorem spatialInverseFourConstant_nonneg (d) : 0 ≤ spatialInverseFourConstant d := by
  unfold spatialInverseFourConstant
  positivity

def finePairAliasGeometricBase (d) (bd : ℝ) := 1 + bd^2*2^d

theorem finePairAliasGeometricBase_nonneg (d bd) :
    0 ≤ finePairAliasGeometricBase d bd := by unfold finePairAliasGeometricBase; positivity

def finePairUniformSpatialPrefactor (d q aD bD C a ρ c0) :=
  ((bD-aD)/aD)^4 * finePairResponseActionBudget d q C a ρ ^ 2 * Real.exp (4*c0)

theorem finePairUniformSpatialPrefactor_nonneg (d q aD bD C a ρ c0) :
    0 ≤ finePairUniformSpatialPrefactor d q aD bD C a ρ c0 := by
  unfold finePairUniformSpatialPrefactor
  positivity

theorem finePairSpatialEnergyPrefactor_uniform_le
    (haD : 0 < aD) (ha : aD ≤ ad) (hb : bd ≤ bD) (hab : ad < bd)
    (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0) (d q C a ρ) :
    finePairSpatialEnergyPrefactor d q ad bd C a ρ ≤
      finePairUniformSpatialPrefactor d q aD bD C a ρ c0 := by
  have had : 0 < ad := haD.trans_le ha
  have hratio0 : 0 ≤ (bd-ad)/ad := by positivity
  have hratio : (bd-ad)/ad ≤ (bD-aD)/aD := by
    apply (div_le_div_iff₀ had haD).mpr
    nlinarith
  have h := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio0 hratio 4)
    (sq_nonneg (finePairResponseActionBudget d q C a ρ))) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htau (by norm_num : (0 : ℝ) ≤ 4))) (by positivity)
      (by positivity)
  unfold finePairSpatialEnergyPrefactor finePairUniformSpatialPrefactor
  rw [(by
    unfold finePairDensityPrefactor densityMargin
    field_simp [had.ne', (had.trans hab).ne']
    ring : finePairDensityPrefactor ad bd = ((bd-ad)/ad)^2), abs_of_nonneg (sq_nonneg _)]
  linarith

theorem finePairAliasActionSpatialBudget_uniform_geometric_le
    (haD : 0 < aD) (ha : aD ≤ ad) (hb : bd ≤ bD) (hab : ad < bd)
    (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0) (d n M q C a ρ η T0) (hT0 : 0 < T0) :
    finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
      finePairUniformSpatialPrefactor d q aD bD C a ρ c0 * 6*2^d*spatialInverseFourConstant d *
        finePairAliasGeometricBase d bD ^ n * n^8 * η^4 *
          Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) / T0^(d-4) := by
  have h : finePairAliasActionSpatialBudget d n M q ad bd C a ρ η T0 ≤
    finePairSpatialEnergyPrefactor d q ad bd C a ρ * 6*2^d*spatialInverseFourConstant d *
      finePairAliasGeometricBase d bd ^ n * n^8 * η^4 *
        Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) / T0^(d-4) := by
    have hPref := finePairSpatialEnergyPrefactor_nonneg d q ad bd C a ρ
    have hc : n.choose 2^2 ≤ (n : ℝ)^4 := by
      have h : n.choose 2 ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
      nlinarith
    have hv : 2^(d*(n-2)) ≤ (2 : ℝ)^(d*n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (by simp))
    have hk : 0 ≤ 6*2^d*spatialInverseFourConstant d / T0^(d-4) := by
      have hi := spatialInverseFourConstant_nonneg d
      positivity
    have h := mul_le_mul (mul_le_mul (finePairResponseCoefficient_square_le d n M q ad bd C a ρ η (haD.trans_le ha) hab) hc (sq_nonneg _) (by positivity)) hv (by positivity)
      (by positivity)
    have hpow : (bd^2*2^d)^n ≤ finePairAliasGeometricBase d bd ^ n :=
      pow_le_pow_left₀ (by positivity) (by simp [finePairAliasGeometricBase]) n
    apply (mul_le_mul_of_nonneg_right h hk).trans
    convert mul_le_mul_of_nonneg_right hpow
      (by positivity :
        0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a ρ*n^8*η^4*
          Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*
            (6*2^d*spatialInverseFourConstant d/T0^(d-4))) using 1 <;> (try simp only [mul_pow, ← pow_mul]) <;> ring
  have hp := finePairSpatialEnergyPrefactor_uniform_le haD ha hb hab htau d q C a ρ
  have hbase := pow_le_pow_left₀ (finePairAliasGeometricBase_nonneg d bd)
    ((by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hb 2) (by positivity : 0 ≤ (2 : ℝ)^d)
      unfold finePairAliasGeometricBase
      linarith : finePairAliasGeometricBase d bd ≤ finePairAliasGeometricBase d bD)) n
  have hi := spatialInverseFourConstant_nonneg d
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul hp hbase (pow_nonneg (finePairAliasGeometricBase_nonneg d bd) n)
    (by simp [finePairUniformSpatialPrefactor_nonneg]))
    (by positivity : 0 ≤ 6*2^d*spatialInverseFourConstant d*n^8*η^4*
      Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)/T0^(d-4))
  grind

def finePairFieldFactorialConstant (d q aD bD C a ρ c0 Csharp) :=
  finePairUniformSpatialPrefactor d q aD bD C a ρ c0 *
    fieldTailConstant Csharp (finePairFieldGeometricBase d bD * 2^12)

def finePairSaddleAliasExponent (d : ℕ) (c0 K : ℝ) :=
  2*c0+c0*K*(d-4)

def finePairSaddleAliasFactorialConstant (d q aD bD C a rho c0 K Cs) :=
  aliasTailConstant
    (finePairUniformSpatialPrefactor d q aD bD C a rho c0 * 6*2^d*spatialInverseFourConstant d)
    Cs (finePairAliasGeometricBase d bD*2^8) (finePairSaddleAliasExponent d c0 K)

theorem finite_fine_pair_saddle_alias_budget_le (hd : 4 ≤ d)
     (haD : 0 < aD) (ha : aD ≤ ad) (hb : bd ≤ bD)
    (hab : ad < bd) (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0)
    (hc0 : 0 ≤ c0) (hK : 0 ≤ K) (M D q J : ℕ)
    (C a rho eta ell N Cs mu) (hN : 0 < N)
    (hell : ell=N*Real.exp (-c0*D)) (hD : (D : ℝ) ≤ K*M)
    (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Cs*mu) (M+1+j) *
      finePairAliasActionSpatialBudget d (M+1+j) M q ad bd C a rho eta ell ≤
      finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K Cs *
        (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K Cs*mu) (M+1) := by
  let A := finePairUniformSpatialPrefactor d q aD bD C a rho c0 * 6*2^d*spatialInverseFourConstant d
  have hA : 0 ≤ A := by
    positivity [finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0,
      spatialInverseFourConstant_nonneg d]
  have hBase := finePairAliasGeometricBase_nonneg d bD
  apply finite_alias_energy_tail_le hA (by positivity) hCs
    (by positivity) (by
    unfold finePairSaddleAliasExponent
    have hdR : (4 : ℝ) ≤ d := by simp_all
    positivity)
    hmu hmu1 M J fun n => finePairAliasActionSpatialBudget d n M q ad bd C a rho eta ell
  intro j _
  let n := M+1+j
  have h := finePairAliasActionSpatialBudget_uniform_geometric_le haD ha hb hab htau d n M q C a rho eta ell (by rw [hell]; positivity)
  have hp := polynomial_count_factor_le n 8
  have hm := mul_le_mul_of_nonneg_left ((by
    rw [div_eq_mul_inv, ← one_div, (by
      have hnat : (d-4 : ℕ) = (d : ℝ)-4 := by
        simp_all
      have hpow : N^(4-(d : ℝ)) = (N^(d-4))⁻¹ := by
        rw [show 4-d = -((d : ℝ)-4) by ring, Real.rpow_neg hN.le,
          ← hnat, Real.rpow_natCast]
      rw [hell, mul_pow, ← Real.exp_nat_mul, hpow, one_div, mul_inv_rev, ← Real.exp_neg,
        mul_comm _]
      grind : 1/ell^(d-4) = N^(4-(d : ℝ))*Real.exp (c0*(↑D)*(d-4))), ← mul_assoc, mul_comm _ (N^_), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hdR : (4 : ℝ) ≤ d := by simp_all
    have hT := mul_le_mul_of_nonneg_right htau (by positivity : 0 ≤ (2 : ℝ)*M)
    have hDK := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ c0*(d-4))
    unfold finePairSaddleAliasExponent
    linarith : Real.exp (2*(exteriorTau ((ad + bd) / (bd - ad)))*M)/ell^(d-4) ≤
    N^(4-(d : ℝ))*Real.exp (finePairSaddleAliasExponent d c0 K*M)))
    (by positivity : 0 ≤ A*finePairAliasGeometricBase d bD^n*n^8*eta^4)
  calc
    _ ≤ A*finePairAliasGeometricBase d bD^n*(n : ℝ)^8*eta^4 *
        (N^(4-(d : ℝ))*Real.exp (finePairSaddleAliasExponent d c0 K*M)) := by
      grind
    _ ≤ A*(eta^4*N^(4-(d : ℝ)))*Real.exp (finePairSaddleAliasExponent d c0 K*M)*
        (finePairAliasGeometricBase d bD*2^8)^n := by
      convert (mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ A*finePairAliasGeometricBase d bD^n*eta^4*N^(4-(d : ℝ))*
      Real.exp (finePairSaddleAliasExponent d c0 K*M))) using 1 <;> (try rw [mul_pow]) <;> ring

theorem poissonCountWeight_mul_pow (x a r) :
    poissonCountWeight x r * a^r = poissonCountWeight (a*x) r := by
  unfold poissonCountWeight
  ring

theorem higherBandTargetScale_max_eq_matched (hr : 2 ≤ r) (N mu) :
    max 1 (higherBandTargetScale d r N mu) = matchedCardinalTargetCutoff d (r-2) N mu := by
  have hnat : (r-2 : ℕ) = (r : ℝ)-2 := by
    simp_all
  unfold higherBandTargetScale matchedCardinalTargetCutoff
  grind

def cardinalGeometryFactorialConstant (d q B C a rho Cs) :=
  cardinalInterpolationFactorialConstant d B a (3*Cs) +
    cardinalTaylorFactorialConstant d q B C a rho (3*Cs)

theorem finite_cardinal_geometry_budget_le (hd : 5 ≤ d)
     (hbd : 0 ≤ bd) (hbdB : bd ≤ B) (q C a rho eta Cs)
    (ha : 0 < a) (hCs : 0 ≤ Cs) (hN : 1 ≤ N) (hmu : 0 < mu)
    (hmu1 : mu ≤ 1) (hmuH : mu*(1+Real.log N) ≤ 1)
    (hTaylor : eta^(4*q)*N^d ≤ 1) :
    ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, cardinalGeometryEnvelope (F := F) q bd C a rho eta
        (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j) ≤
      cardinalGeometryFactorialConstant d q B C a rho Cs * eta^4*N^(-(d : ℝ))*mu^2 := by
  let f := fun r => poissonCountWeight (3*Cs*mu) r *
    (cardinalAliasSpatialComponent d r bd a eta (matchedCardinalTargetCutoff d (r-2) N mu) +
      cardinalTaylorSpatialComponent d r q bd C a rho eta)
  have hf r : 0 ≤ f r := by
    unfold f
    have h := poissonCountWeight_nonneg (by positivity : 0 ≤ 3*Cs*mu) r
    have hb : 0 ≤ cardinalDefectSquareBudget d r (matchedCardinalTargetCutoff d (r-2) N mu) := by
      have hT : 1 ≤ matchedCardinalTargetCutoff d (r-2) N mu := le_max_left _ _
      have hlog : 0 ≤ 1+Real.log (matchedCardinalTargetCutoff d (r-2) N mu) := by
        linarith [Real.log_nonneg hT]
      unfold cardinalDefectSquareBudget spatialUnaryIntegralConstant
      positivity
    unfold cardinalAliasSpatialComponent cardinalTaylorSpatialComponent
      cardinalRawAliasCoefficient cardinalRawTaylorCoefficient spatialScaleIntegralConstant
    positivity
  have hmajor : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, cardinalGeometryEnvelope (F := F) q bd C a rho eta
        (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j) ≤
        ∑ j ∈ Finset.range (D-2), f (3+j) := by
    gcongr with j
    have h := mul_le_mul_of_nonneg_left (cardinalGeometryEnvelope_integrable_and_le (n := 3+j) (F := F)
      hd (by omega) q bd C a rho eta (T := max 1 (higherBandTargetScale d (3+j) N mu))
        (by simp)).2 (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu) (3+j))
    have cardinalRawSpatialEnergyBudget_split (n T) : cardinalRawSpatialEnergyBudget d n q bd C a rho eta T =
      cardinalAliasSpatialComponent d n bd a eta T + cardinalTaylorSpatialComponent d n q bd C a rho eta := by
      unfold cardinalRawSpatialEnergyBudget cardinalAliasSpatialComponent cardinalTaylorSpatialComponent
      ring
    rw [cardinalRawSpatialEnergyBudget_split, higherBandTargetScale_max_eq_matched (by omega)] at h
    rw [higherBandTargetScale_max_eq_matched (by omega)]
    convert h using 1
    grind [poissonCountWeight_mul_pow]
  apply (hmajor.trans (finite_refined_sum_le_start_two D f hf)).trans
  unfold f
  simp_rw [show ∀ j : ℕ, 2+j-2=j from by simp, mul_add]
  rw [Finset.sum_add_distrib]
  exact (add_le_add ((by
    have hd := (by omega : 0 < d)
    let P := cardinalInterpolationEnergyPrefactor d a * eta^4*N^(-(d : ℝ))
    have hP : 0 ≤ P := by unfold P cardinalInterpolationEnergyPrefactor; positivity
    have hBase := cardinalSpatialGeometricBase_nonneg B (16*spatialUnaryIntegralConstant d)
    simpa only [show ∀ j : ℕ, 2+j-2=j from by simp] using
      (finite_interpolation_defect_tail_le hP (by positivity)
      (by positivity : 0 ≤ cardinalSpatialGeometricBase B _*2^2) hmu (D-1)
      (fun n => cardinalAliasSpatialComponent d n bd a eta (matchedCardinalTargetCutoff d (n-2) N mu)) (by
        intro j hj
        have hp := polynomial_count_factor_le (2+j) 2
        rw [show 2+j-2=j by omega]
        apply ((by
          have cardinalAliasSpatialComponent_geometric_le (n T) (hT : 1 ≤ T) : cardinalAliasSpatialComponent d n bd a eta T ≤
            cardinalInterpolationEnergyPrefactor d a * cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^n *
              n^2*eta^4*T^(-(d : ℝ))*(1+Real.log T)^(n-2) := by
            have hκ : 0 ≤ 16*spatialUnaryIntegralConstant d := by unfold spatialUnaryIntegralConstant; positivity
            have hp := cardinal_monomial_geometric_le hbd hbdB hκ n
            have hA : 0 ≤ cardinalInterpolationEnergyPrefactor d a := by unfold cardinalInterpolationEnergyPrefactor; positivity
            have hlog : 0 ≤ 1+Real.log T := by linarith [Real.log_nonneg hT]
            convert mul_le_mul_of_nonneg_right hp
              (by positivity : 0 ≤ cardinalInterpolationEnergyPrefactor d a*n^2*eta^4*T^(-(d : ℝ))*(1+Real.log T)^(n-2)) using 1 <;> dsimp [cardinalAliasSpatialComponent, cardinalRawAliasCoefficient, cardinalDefectSquareBudget, cardinalInterpolationEnergyPrefactor]
            all_goals ring
          have h := cardinalAliasSpatialComponent_geometric_le (2+j) (matchedCardinalTargetCutoff d j N mu) (le_max_left _ _)
          have hA : 0 ≤ cardinalInterpolationEnergyPrefactor d a := by unfold cardinalInterpolationEnergyPrefactor; positivity
          have hBase := cardinalSpatialGeometricBase_nonneg B (16*spatialUnaryIntegralConstant d)
          have hh := mul_le_mul_of_nonneg_left ((by
            have hNpos := lt_of_lt_of_le zero_lt_one hN
            have hH : 0 < 1+Real.log N := by linarith [Real.log_nonneg hN]
            let T := N*(mu*(1+Real.log N))^((j : ℝ)/d)
            by_cases hT : 1 ≤ T
            · exact max_eq_right hT ▸ target_cutoff_defect_budget_le (Nat.ne_of_gt hd) hNpos hmu j hT
                ((by
                  have h := Real.rpow_le_one (by positivity) hmuH (by positivity : 0 ≤ (j : ℝ) / d)
                  nlinarith))
            · rw [max_eq_left (le_of_not_ge hT), Real.one_rpow, Real.log_one, add_zero, one_pow, mul_one]
              have hN' : 0 < N := by positivity
              have hH : 0 < 1 + Real.log N := by linarith [Real.log_nonneg hN]
              have hTp : 0 < N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d) := by positivity
              rw [← target_cutoff_inverse_budget (Nat.ne_of_gt hd) hN' hmu hH j]
              have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hTp (lt_of_not_ge hT).le
                (by exact neg_nonpos.mpr (Nat.cast_nonneg d))
              have hH1 : 1 ≤ (1 + Real.log N) ^ j :=
                one_le_pow₀ (by linarith [Real.log_nonneg hN])
              nlinarith : max 1 (N*(mu*(1+Real.log N))^((j : ℝ)/d))^(-(d : ℝ)) *
            (1+Real.log (max 1 (N*(mu*(1+Real.log N))^((j : ℝ)/d))))^j ≤ N^(-(d : ℝ))/mu^j))
            (by positivity : 0 ≤ cardinalInterpolationEnergyPrefactor d a *
              cardinalSpatialGeometricBase B _^(2+j)*(2+j : ℕ)^2*eta^4)
          grind [matchedCardinalTargetCutoff] : cardinalAliasSpatialComponent d (2+j) bd a eta (matchedCardinalTargetCutoff d j N mu) ≤
          cardinalInterpolationEnergyPrefactor d a *
            cardinalSpatialGeometricBase B (16*spatialUnaryIntegralConstant d)^(2+j) *
              (2+j : ℕ)^2 * eta^4*N^(-(d : ℝ))/mu^j)).trans
        convert mul_le_mul_of_nonneg_left hp
          (by positivity : 0 ≤ P*cardinalSpatialGeometricBase B _^(2+j)/mu^j) using 1 <;> unfold P <;> (try simp only [mul_pow, show 2+j-2=j by omega]) <;> ring)).trans_eq (by grind [cardinalInterpolationFactorialConstant]) : ∑ j ∈ Finset.range (D-1), poissonCountWeight ((3*Cs)*mu) (2+j) *
    cardinalAliasSpatialComponent d (2+j) bd a eta (matchedCardinalTargetCutoff d j N mu) ≤
    cardinalInterpolationFactorialConstant d B a (3*Cs) * eta^4*N^(-(d : ℝ))*mu^2)) (finite_cardinal_taylor_budget_le hbd hbdB d q (D-1) C a rho eta (3*Cs)
    (by positivity) (by positivity) hmu.le hmu1 hTaylor)).trans_eq (by unfold cardinalGeometryFactorialConstant; ring)

theorem finite_fine_field_geometry_budget_le [NeZero d] (hd : 5 ≤ d) (hD : 3 ≤ D)
     (haD : 0 < aD) (had : aD ≤ ad) (hbd : bd ≤ bD)
    (hab : ad < bd) (htau : exteriorTau ((ad+bd)/(bd-ad)) ≤ c0)
    (M q C a rho eta ell N Cs mu) (hell : 0 < ell)
    (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, fineFieldGeometryEnvelope ad bd ell N M q C a rho eta U
        ∂fullSpatialPatchDesign d (3+j) ≤
      finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs) * eta^4 *
        Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (ell^(2-(d : ℝ)))^2 * mu^4 := by
  let f := fun r => poissonCountWeight (Cs*mu) r *
    ∫ U, fineFieldGeometryEnvelope ad bd ell N M q C a rho eta U
      ∂fullSpatialPatchDesign d r
  rw [finite_refined_sum_eq_start_four D hD f (by
    have fineFieldGeometryEnvelope_count_three (U : Fin 3 → Covariate d) : fineFieldGeometryEnvelope ad bd ell N M q C a rho eta U = 0 := by
      have hs : (Finset.univ : Finset (Fin 3)).powerset.filter
          (fun S => 4 ≤ S.card ∧ Even S.card) = ∅ := by
        rfl
      unfold fineFieldGeometryEnvelope
      grind
    simp [f, fineFieldGeometryEnvelope_count_three])]
  have hmajor : ∑ j ∈ Finset.range (D-3), f (4+j) ≤
      ∑ j ∈ Finset.range (D-3), poissonCountWeight (3*Cs*mu) (4+j) *
        finePairEvenActionSpatialBudget d (4+j) M q ad bd C a rho eta ell := by
    gcongr with j
    convert mul_le_mul_of_nonneg_left
      (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := 4+j) (by omega)
        ad bd ell N hell M q C a rho eta).2
      (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu) (4+j)) using 1
    grind [poissonCountWeight_mul_pow]
  exact hmajor.trans ((by
    have hP : 0 ≤ finePairUniformSpatialPrefactor d q aD bD C a rho c0 * eta^4 *
      Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (ell^(2-(d : ℝ)))^2 := by positivity [finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0]
    have finePairEvenActionSpatialBudget_uniform_geometric_le (n) : finePairEvenActionSpatialBudget d n M q ad bd C a rho eta ell ≤
      finePairUniformSpatialPrefactor d q aD bD C a rho c0 * finePairFieldGeometricBase d bD ^ n *
        n^12 * eta^4 * Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) * (ell^(2-(d : ℝ)))^2 := by
      have h : finePairEvenActionSpatialBudget d n M q ad bd C a rho eta ell ≤
        finePairSpatialEnergyPrefactor d q ad bd C a rho * finePairFieldGeometricBase d bd ^ n *
          n^12 * eta^4 * Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M) *
            (ell^(2-(d : ℝ)))^2 := by
        have h := mul_le_mul_of_nonneg_right (finePairResponseCoefficient_square_le d n M q ad bd C a rho eta (haD.trans_le had) hab)
          (by unfold fineFieldSubsetEnergyBase; positivity : 0 ≤ fineFieldSubsetEnergyBase d ^ n * n^8*(ell^(2-(d : ℝ)))^2)
        have hpow : (bd^2*fineFieldSubsetEnergyBase d)^n ≤ finePairFieldGeometricBase d bd ^ n :=
          pow_le_pow_left₀ (by unfold fineFieldSubsetEnergyBase; positivity)
            (by simp [finePairFieldGeometricBase]) n
        have hm := mul_le_mul_of_nonneg_right hpow
          (by positivity [finePairSpatialEnergyPrefactor_nonneg d q ad bd C a rho] :
            0 ≤ finePairSpatialEnergyPrefactor d q ad bd C a rho * n^12 * eta^4 *
              Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*(ell^(2-(d : ℝ)))^2)
        unfold finePairEvenActionSpatialBudget
        have hh := h.trans (by
          convert hm using 1 <;> simp only [mul_pow] <;> ring)
        linarith
      have hp := finePairSpatialEnergyPrefactor_uniform_le haD had hbd hab htau d q C a rho
      have hbase := pow_le_pow_left₀ (finePairFieldGeometricBase_nonneg d bd)
        ((by
          have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hbd 2)
            (by unfold fineFieldSubsetEnergyBase; positivity : 0 ≤ fineFieldSubsetEnergyBase d)
          unfold finePairFieldGeometricBase
          linarith : finePairFieldGeometricBase d bd ≤ finePairFieldGeometricBase d bD)) n
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul hp hbase (pow_nonneg (finePairFieldGeometricBase_nonneg d bd) n)
        (by simp [finePairUniformSpatialPrefactor_nonneg]))
        (by positivity : 0 ≤ n^12*eta^4*Real.exp (2*exteriorTau ((ad+bd)/(bd-ad))*M)*(ell^(2-(d : ℝ)))^2)
      linarith
    exact (finite_polynomial_field_count_tail_le hP (by positivity) (finePairFieldGeometricBase_nonneg d bD)
      hmu hmu1 12 (D - 3) (fun n => finePairEvenActionSpatialBudget d n M q ad bd C a rho eta ell)
      fun j _ => (finePairEvenActionSpatialBudget_uniform_geometric_le _).trans_eq
        (by ring)).trans_eq (by grind [finePairFieldFactorialConstant])))

section
attribute [local instance] Classical.propDecidable
theorem completeSourceHigherGeometryEnvelope_integral_eq [NeZero d]
    (hd : 5 ≤ d) (hr : 2 ≤ r) (aD bD c0 ell N mu M R q C a rho eta) (hell : 1 ≤ ell) (hellN : ell ≤ N) :
    ∫ U, completeSourceHigherGeometryEnvelope (D := D)
      aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d r =
      4*(∫ U, cardinalGeometryEnvelope (F := D) q (bD-(M : ℝ)⁻¹) C a rho eta
          (max 1 (higherBandTargetScale d r N mu)) U ∂fullSpatialPatchDesign d r +
        (if M<r then ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
          (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
          (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d r else 0) +
        (if M<r then ∫ U, finePairAliasGeometryEnvelope
          (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d r else 0) +
        ∫ U, fineFieldGeometryEnvelope
          (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d r) := by
  have hA := (cardinalGeometryEnvelope_integrable_and_le (F := D) hd hr q
    (bD-(M : ℝ)⁻¹) C a rho eta (T := max 1 (higherBandTargetScale d r N mu)) (by simp)).1
  have hB := ordinaryFineAliasFamilyResponseSquareEnvelope_integrable (n := r) (F := D) hd
    (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
    (fun t => higherBandTargetScale d t N mu) hell fun t ht => by
      have h := (Finset.mem_filter.mp ht).2
      grind
  have hP := (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N (by positivity) hellN M q C a rho eta).1
  have hF := (fineFieldGeometryEnvelope_integrable_and_le (d := d) (n := r) (by omega)
    (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N (by positivity) M q C a rho eta).1
  unfold completeSourceHigherGeometryEnvelope
  by_cases hMr : M<r
  · rw [integral_const_mul]
    have h1 := integral_add ((hA.add hB).add hP) hF
    have h2 := integral_add (hA.add hB) hP
    have h3 := integral_add hA hB
    simp_all
  · simp [if_neg hMr]
    rw [integral_const_mul,integral_add hA hF]

theorem finite_complete_higher_geometry_energy_le {d D : ℕ} [NeZero d]
    (hd : 5 ≤ d) (hD : 3 ≤ D) (aD bD c0 K ell N mu) (M R q : ℕ)
    (C a rho eta Cs Eord) (haD : 0 < aD) (ha : 0 < a)
    (hshrink : aD+(M : ℝ)⁻¹ < bD-(M : ℝ)⁻¹)
    (htau : exteriorTau ((aD+(M : ℝ)⁻¹+(bD-(M : ℝ)⁻¹))/
      (bD-(M : ℝ)⁻¹-(aD+(M : ℝ)⁻¹))) ≤ c0)
    (hc0 : 0 ≤ c0) (hK : 0 ≤ K) (hCs : 0 ≤ Cs)
    (hell : 1 ≤ ell) (hellN : ell ≤ N) (hcut : ell=N*Real.exp (-c0*D))
    (hDM : (D : ℝ) ≤ K*M) (hmu : 0 < mu) (hmu1 : mu ≤ 1)
    (hmuH : mu*(1+Real.log N) ≤ 1) (hTaylor : eta^(4*q)*N^d ≤ 1)
    (hfield : Real.exp (2*exteriorTau ((aD+(M : ℝ)⁻¹+(bD-(M : ℝ)⁻¹))/
        (bD-(M : ℝ)⁻¹-(aD+(M : ℝ)⁻¹)))*M) * (ell^(2-(d : ℝ)))^2 * mu^4 ≤
        mu^2*N^(-(d : ℝ)))
    (hord : ∑ j ∈ Finset.range (D-M), poissonCountWeight (Cs*mu) (M+1+j) *
      ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
        (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
        (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d (M+1+j) ≤ Eord) :
    ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 + Eord +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ))) := by
  have hN : 1 ≤ N := hell.trans hellN
  have had : aD ≤ aD+(M : ℝ)⁻¹ := by simp
  have hbd : bD-(M : ℝ)⁻¹ ≤ bD := by simp
  have hA := finite_cardinal_geometry_budget_le (D := D) (F := D) hd (by linarith) hbd q C a rho eta Cs ha hCs hN hmu hmu1 hmuH hTaylor
  have hP : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
    (if M<3+j then ∫ U, finePairAliasGeometryEnvelope
      (aD + (↑M)⁻¹) (bD - (↑M)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0) ≤
    finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
      (eta^4*N^(4-(d : ℝ))) *
        poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) := by
    let f := fun r => poissonCountWeight (3*Cs*mu) r *
      finePairAliasActionSpatialBudget d r M q (aD + (↑M)⁻¹) (bD - (↑M)⁻¹) C a rho eta ell
    have hf r : 0 ≤ f r := by
      unfold f finePairAliasActionSpatialBudget
      have h := poissonCountWeight_nonneg (by positivity : 0 ≤ 3*Cs*mu) r
      have hK := spatialInverseFourConstant_nonneg d
      positivity
    have hmajor : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
        (if M<3+j then ∫ U, finePairAliasGeometryEnvelope
          (aD + (↑M)⁻¹) (bD - (↑M)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0) ≤
        ∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0 := by
      gcongr with j
      by_cases hMj : M<3+j
      · simp [if_pos hMj]
        convert mul_le_mul_of_nonneg_left
          (finePairAliasGeometryEnvelope_integrable_and_le (d := d) (n := 3+j) (by omega)
            (aD + (↑M)⁻¹) (bD - (↑M)⁻¹) ell N (by positivity) hellN M q C a rho eta).2
          (poissonCountWeight_nonneg (by positivity : 0 ≤ Cs*mu) (3+j)) using 1
        grind [poissonCountWeight_mul_pow]
      · simp [if_neg hMj]
    apply (hmajor.trans (finite_refined_gated_sum_le_tail D M f hf)).trans
    exact finite_fine_pair_saddle_alias_budget_le (by omega) haD had hbd hshrink htau hc0 hK M D q _
      C a rho eta ell N _ mu (lt_of_lt_of_le zero_lt_one hN) hcut hDM (by positivity) hmu.le hmu1
  have hF := finite_fine_field_geometry_budget_le hd hD haD had hbd hshrink htau M q C a rho eta
    ell N Cs mu (by positivity) hCs hmu.le hmu1
  have hFconst : 0 ≤ finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs) := by
    unfold finePairFieldFactorialConstant fieldTailConstant
    have hPre := finePairUniformSpatialPrefactor_nonneg d q aD bD C a rho c0
    have hP4 := poissonCountWeight_nonneg (by positivity [finePairFieldGeometricBase_nonneg d bD] :
      0 ≤ 3*Cs*(finePairFieldGeometricBase d bD*2^12)) 4
    positivity
  have hFs := mul_le_mul_of_nonneg_left hfield
    (mul_nonneg hFconst (by positivity : 0 ≤ eta^4))
  let f := fun r => poissonCountWeight (Cs*mu) r *
    ∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := D)
      (ordinaryFineAliasTargetSet d D ell N mu) M R q aD bD c0 C a rho eta ell
      (fun t => higherBandTargetScale d t N mu) U ∂fullSpatialPatchDesign d r
  have hf r : 0 ≤ f r := mul_nonneg (poissonCountWeight_nonneg (by positivity) r)
    (integral_nonneg fun U => ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ U)
  have hO := (finite_refined_gated_sum_le_tail D M f hf).trans hord
  have heq : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j) =
      4*(∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
        ∫ U, cardinalGeometryEnvelope (F := D) q (bD-(M : ℝ)⁻¹) C a rho eta
          (max 1 (higherBandTargetScale d (3+j) N mu)) U ∂fullSpatialPatchDesign d (3+j) +
        (∑ j ∈ Finset.range (D-2), if M<3+j then f (3+j) else 0) +
        ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
          (if M<3+j then ∫ U, finePairAliasGeometryEnvelope
            (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j) else 0) +
        ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
          ∫ U, fineFieldGeometryEnvelope
            (aD+(M : ℝ)⁻¹) (bD-(M : ℝ)⁻¹) ell N M q C a rho eta U ∂fullSpatialPatchDesign d (3+j)) := by
    have hInt j := completeSourceHigherGeometryEnvelope_integral_eq (r := 3+j) (D := D)
      hd (by omega) aD bD c0 ell N mu M R q C a rho eta hell hellN
    simp_rw [hInt]
    try unfold f
    have halg (w A B P F : ℝ) : w*(4*(A+B+P+F))=4*(w*A+w*B+w*P+w*F) := by ring
    simp_rw [halg,mul_ite,mul_zero]
    rw [←Finset.mul_sum]
    simp [Finset.sum_add_distrib]
  linarith

def completeGeometryExteriorConstant (d) (Cs Chi : ℝ) :=
  max 1 (Cs * (3*2^d*Chi^2))

theorem completeSourceGeometryEnvelope_exterior_integral_of_three_le
    (D M R q n) (h3 : 3 ≤ n) (hn : D < n)
    (aD bD c0 ell N mu C a rho eta Chi Bl) :
    ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl n U
      ∂fullSpatialPatchDesign d n = (3*2^d*Chi^2)^n*eta^4*(Bl+1)^2 := by
  rcases n with _|_|_|n
  · omega
  · omega
  · omega
  · exact completeSourceGeometryEnvelope_exterior_integral D M R q n
      aD bD c0 ell N mu C a rho eta Chi Bl hn

def completeGeometryRadialConstant (d B a rho Cs) :=
  27*Cs^2*B^4*((2*rho+a)/a^2)^4*2^d*spatialExponentialConstant d

end

def completeGeometryDefectConstant (d q B C a rho Cs) :=
  1+|completeGeometryRadialConstant d B a rho Cs|+
    4*|cardinalGeometryFactorialConstant d q B C a rho Cs|

def completeGeometryFieldConstant (d q aD bD C a rho c0 Cs) :=
  1+4*|finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)|

def completeGeometryAliasConstant (d q aD bD C a rho c0 K Cs Cord) :=
  1+4*|Cord|+4*|finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)|

theorem completeGeometryDefectConstant_pos (d q B C a rho Cs) :
    0 < completeGeometryDefectConstant d q B C a rho Cs := by
  unfold completeGeometryDefectConstant
  positivity

theorem completeGeometryFieldConstant_pos (d q aD bD C a rho c0 Cs) :
    0 < completeGeometryFieldConstant d q aD bD C a rho c0 Cs := by
  unfold completeGeometryFieldConstant
  positivity

theorem completeGeometryAliasConstant_pos (d q aD bD C a rho c0 K Cs Cord) :
    0 < completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord := by
  unfold completeGeometryAliasConstant
  positivity

theorem four_component_raw_energy_algebra
    (hmu : 0 ≤ mu) (hPd : 0 ≤ Pdef) (hPal : 0 ≤ Pal) (hPlo : 0 ≤ Plo)
    (hPloPal : Plo ≤ Pal) (hAo : 0 ≤ Ao) (hAp : 0 ≤ Ap) (M) :
    A2*Pdef+4*(Ad*Pdef+Ao*Pal*poissonCountWeight (Ao*mu) (M+1)+
      Ap*Plo*poissonCountWeight (Ap*mu) (M+1)+Af*Pdef) ≤
      3*(1+|A2|+4*|Ad|+(1+4*|Af|))*Pdef+
      3*(1+4*|Ao|+4*|Ap|)*Pal*poissonCountWeight ((1+4*|Ao|+4*|Ap|)*mu) (M+1) := by
  let C6 := 1+4*|Ao|+4*|Ap|
  have hC6 : 0 ≤ C6 := by positivity
  have hAoC : Ao ≤ C6 := by
    grind
  have hApC : Ap ≤ C6 := by
    grind
  have ho := mul_le_mul_of_nonneg_left (poissonCountWeight_mono (mul_nonneg hAo hmu)
    (mul_le_mul_of_nonneg_right hAoC hmu) (M+1)) (mul_nonneg hAo hPal)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hPloPal hAp) (poissonCountWeight_mono (mul_nonneg hAp hmu)
    (mul_le_mul_of_nonneg_right hApC hmu) (M+1)) (poissonCountWeight_nonneg (by positivity) _)
    (by positivity)
  have hcoef : 4*(Ao+Ap) ≤ 3*C6 := by
    grind
  have hAli := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg hPal (poissonCountWeight_nonneg (mul_nonneg hC6 hmu) (M+1)))
  have hDef : A2+4*Ad+4*Af ≤ 3*(1+|A2|+4*|Ad|+(1+4*|Af|)) := by
    grind
  nlinarith

theorem completeSourceGeometryEnvelope_refined_integral
    (D M R q j) (hj : 3+j ≤ D) (aD bD c0 ell N mu C a rho eta Chi Bl) :
    ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl _ U
      ∂fullSpatialPatchDesign d (3+j) =
      ∫ U, completeSourceHigherGeometryEnvelope (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j) := by
  have hcast : 3+j=j+3 := by omega
  rw [hcast] at hj ⊢
  simp [completeSourceGeometryEnvelope,if_pos hj]

theorem completeSourceGeometryEnvelope_factorial_from_higher (hd : 0 < d)
    (D M R q n : ℕ) (hD : 3 ≤ D)
    (aD bD c0 K ell N mu C a rho eta Chi Bl Cs Cord tau)
    (hN : 0 < N) (hCs : 0 ≤ Cs) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hbd : 0 ≤ bD-(M : ℝ)⁻¹) (hbdB : bD-(M : ℝ)⁻¹ ≤ bD)
    (hCord : 0 ≤ Cord)
    (hCal : 0 ≤ finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs))
    (htau : 0 ≤ tau)
    (hhigher : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j) *
      ∫ U, completeSourceHigherGeometryEnvelope (D := D)
        aD bD c0 ell N mu M R q C a rho eta U ∂fullSpatialPatchDesign d (3+j) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 +
        Cord*(eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)))*poissonCountWeight (Cord*mu) (M+1) +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ)))) :
    ∑ r ∈ Finset.range (n+1), poissonCountWeight (Cs*mu) r *
      ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl r U
        ∂fullSpatialPatchDesign d r ≤
      3*(completeGeometryDefectConstant d q bD C a rho Cs+
        completeGeometryFieldConstant d q aD bD C a rho c0 Cs)*eta^4*mu^2*N^(-(d : ℝ)) +
      3*completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord*eta^4*
        (Real.exp (2*tau*M)*N^(4-(d : ℝ)))*
          poissonCountWeight (completeGeometryAliasConstant d q aD bD C a rho c0 K Cs Cord*mu) (M+1) +
      Real.exp (completeGeometryExteriorConstant d Cs Chi)*eta^4*(Bl+1)^2*
        poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1) := by
  let e := fun r => ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl r U
    ∂fullSpatialPatchDesign d r
  have he r : 0 ≤ e r := integral_nonneg
    fun U => completeSourceGeometryEnvelope_nonneg D M R q aD bD c0 ell N mu C a rho eta Chi Bl r U
  have he0 : e 0=0 := by simp [e,completeSourceGeometryEnvelope]
  have he1 : e 1=0 := by simp [e,completeSourceGeometryEnvelope]
  have hp : poissonCountWeight (Cs*mu) 2 *
    ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu
      C a rho eta Chi Bl 2 U ∂fullSpatialPatchDesign d 2 ≤
    completeGeometryRadialConstant d bD a rho Cs * eta^4*mu^2*N^(-(d : ℝ)) := by
    apply (mul_le_mul_of_nonneg_left (((finePairCountTwoGeometryEnvelope_integrable_and_le hd _ _ _ _ hN).2)) (poissonCountWeight_nonneg (by positivity) 2)).trans
    have hp : (bD-(M : ℝ)⁻¹)^4 ≤ bD^4 := by gcongr
    let K := 27*Cs^2*((2*rho+a)/a^2)^4*2^d*spatialExponentialConstant d *
      eta^4*mu^2/N^d
    have hK : 0 ≤ K := by
      have := spatialExponentialConstant_nonneg d
      positivity
    convert mul_le_mul_of_nonneg_right hp hK using 1 <;> simp [poissonCountWeight, finePairCountTwoSpatialBudget, completeGeometryRadialConstant]
      <;> unfold K <;> norm_num <;> ring
  have ht : ∑ j ∈ Finset.range (n+1), poissonCountWeight (Cs*mu) (D+1+j) *
    ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu
      C a rho eta Chi Bl _ U ∂fullSpatialPatchDesign d (D+1+j) ≤
    Real.exp (completeGeometryExteriorConstant d Cs Chi) * eta^4*(Bl+1)^2 *
      poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1) := by
    let B := 3*2^d*Chi^2
    let P := eta^4*(Bl+1)^2
    let ch := completeGeometryExteriorConstant d Cs Chi
    have hB : 0 ≤ B := by positivity
    have hP : 0 ≤ P := by positivity
    have hbase : Cs*B ≤ ch := le_max_right _ _
    have heq j :
        ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu
          C a rho eta Chi Bl _ U ∂fullSpatialPatchDesign d (D+1+j) =
        B^(D+1+j)*P := by
      grind [completeSourceGeometryEnvelope_exterior_integral_of_three_le]
    simp_rw [heq]
    have hterm j : poissonCountWeight (Cs*mu) (D+1+j) * (B^(D+1+j)*P) =
        P * poissonCountWeight (Cs*B*mu) (D+1+j) := by
      unfold poissonCountWeight
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have ht := finite_poissonCountWeight_tail_le (by positivity : 0 ≤ Cs*B*mu) (D+1) (n+1)
    have hexp : Real.exp (Cs*B*mu) ≤ Real.exp ch := by
      simpa using (mul_le_of_le_one_right (mul_nonneg hCs hB) hmu1).trans hbase
    have h := mul_le_mul hexp (poissonCountWeight_mono (by positivity)
      (mul_le_mul_of_nonneg_right hbase hmu) (D+1)) (poissonCountWeight_nonneg (by positivity) _)
      (by positivity)
    nlinarith
  have hh : ∑ j ∈ Finset.range (D-2), poissonCountWeight (Cs*mu) (3+j)*e (3+j) ≤
      4*(cardinalGeometryFactorialConstant d q bD C a rho Cs*eta^4*N^(-(d : ℝ))*mu^2 +
        Cord*(eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)))*poissonCountWeight (Cord*mu) (M+1) +
        finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs) *
          (eta^4*N^(4-(d : ℝ))) *
          poissonCountWeight (finePairSaddleAliasFactorialConstant d q aD bD C a rho c0 K (3*Cs)*mu) (M+1) +
        finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs)*eta^4*mu^2*N^(-(d : ℝ))) := by
    apply le_trans (le_of_eq ?_) hhigher
    apply Finset.sum_congr rfl
    unfold e
    grind [completeSourceGeometryEnvelope_refined_integral]
  have hPloPal : eta^4*N^(4-(d : ℝ)) ≤ eta^4*Real.exp (2*tau*M)*N^(4-(d : ℝ)) := by
    have heone : 1 ≤ Real.exp (2*tau*M) := Real.one_le_exp (by positivity)
    have h := mul_le_mul_of_nonneg_left heone (by positivity : 0 ≤ eta^4*N^(4-(d : ℝ)))
    linarith
  have ha := four_component_raw_energy_algebra hmu
    (by positivity : 0 ≤ eta^4*mu^2*N^(-(d : ℝ)))
    (by positivity)
    (by positivity) hPloPal hCord hCal M
    (A2 := completeGeometryRadialConstant d bD a rho Cs)
    (Ad := cardinalGeometryFactorialConstant d q bD C a rho Cs)
    (Af := finePairFieldFactorialConstant d q aD bD C a rho c0 (3*Cs))
  apply (finite_count_energy_from_blocks (by positivity) n D (by omega)
    e he he0 he1 _ _ _ hp hh ht).trans
  convert add_le_add_right ha
    (Real.exp (completeGeometryExteriorConstant d Cs Chi)*eta^4*(Bl+1)^2*
      poissonCountWeight (completeGeometryExteriorConstant d Cs Chi*mu) (D+1)) using 1 <;> (try dsimp [e,completeGeometryDefectConstant,completeGeometryFieldConstant,completeGeometryAliasConstant]) <;> ring

def rawCostConstants (CB C5 C6 C7 cf ch : ℝ) : Fin 7 → ℝ :=
  ![1, C6, ch, 1 + CB ^ 2, 3 * (C5 + C7) * cf ^ 4,
    3 * C6 ^ 2 * cf ^ 4, Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2]

def rawCostConstant (CB C5 C6 C7 cf ch) :=
  Finset.univ.sup' (by simp) (rawCostConstants CB C5 C6 C7 cf ch)

theorem rawCostConstant_ge (CB C5 C6 C7 cf ch i) :
    rawCostConstants CB C5 C6 C7 cf ch i ≤ rawCostConstant CB C5 C6 C7 cf ch :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem rawCostConstant_ge_one (CB C5 C6 C7 cf ch) :
    1 ≤ rawCostConstant CB C5 C6 C7 cf ch := rawCostConstant_ge _ _ _ _ _ _ 0

theorem inverse_volume_pair_energy {n v mu eta4 h4s cf F : ℝ}
    (hv : 0 < v) (hmu : mu = n * v) (heta : eta4 = cf ^ 4 * h4s) :
    v⁻¹ * (eta4 * mu ^ 2 * F) = cf ^ 4 * (n ^ 2 * v * h4s * F) := by
  grind

theorem raw_energy_cost_bound
    (hv : 0 < v) (hmu : mu = n * v) (hn : 0 ≤ n) (hp4s : 0 ≤ h4s)
    (heta : eta4 = cf ^ 4 * h4s) (hB : 1 ≤ B) (hBl : 0 ≤ Bl)
    (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7)
    (hcf : 0 ≤ cf) (hch : 0 ≤ ch) (hFdef : 0 ≤ Fdef) (hFal : 0 ≤ Fal)
    (hcost : Bl ≤ CB * B) (M D)
    (hE : E ≤ 3 * (C5 + C7) * eta4 * mu ^ 2 * Fdef +
      3 * C6 * eta4 * Fal * (C6 * mu) ^ (M + 1) / (M + 1).factorial +
      Real.exp ch * eta4 * (Bl + 1) ^ 2 * (ch * mu) ^ (D + 1) / (D + 1).factorial) :
    let CG := rawCostConstant CB C5 C6 C7 cf ch
    1 + Bl ^ 2 + v⁻¹ * E ≤ CG * (B ^ 2 + n ^ 2 * v * h4s * Fdef +
      n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial +
      n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) := by
  let CG := rawCostConstant CB C5 C6 C7 cf ch
  change _ ≤ CG * _
  have hCG : 1 ≤ CG := rawCostConstant_ge_one _ _ _ _ _ _
  have hC6G : C6 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 1
  have hchG : ch ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 2
  have hBG : 1 + CB ^ 2 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 3
  have hpG : 3 * (C5 + C7) * cf ^ 4 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 4
  have haG : 3 * C6 ^ 2 * cf ^ 4 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 5
  have htG : Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2 ≤ CG :=
    rawCostConstant_ge _ _ _ _ _ _ 6
  have hB0 : 0 ≤ B := by positivity
  have hmu0 : 0 ≤ mu := by simp_all
  have hCG0 : 0 ≤ CG := by positivity
  have hb2 : Bl ^ 2 ≤ CB ^ 2 * B ^ 2 := by
    calc
      _ ≤ (CB * B) ^ 2 := by gcongr
      _ = _ := by ring
  have hb1 : 1 ≤ B ^ 2 := by nlinarith only [hB]
  have hbase : 1 + Bl ^ 2 ≤ CG * B ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hBG (sq_nonneg B)
    linarith
  have hp : v⁻¹ * (3 * (C5 + C7) * eta4 * mu ^ 2 * Fdef) ≤
      CG * (n ^ 2 * v * h4s * Fdef) := by
    calc
      _ = 3 * (C5 + C7) * cf ^ 4 * n ^ 2 * v * h4s * Fdef := by
        grind
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hpG
          (by positivity : 0 ≤ n ^ 2 * v * h4s * Fdef) using 1 <;> ring
  have factorial_succ_energy_reduction {c F : ℝ} (hc : 0 ≤ c) (hcC : c ≤ CG) (hF : 0 ≤ F) (m) : v⁻¹ * (eta4 * F * (c * mu) ^ (m + 1) / (m + 1).factorial) ≤
    c * cf ^ 4 * n * h4s * F * (CG * mu) ^ m / (m + 1).factorial := by
    have hmu0 : 0 ≤ mu := by simp_all
    calc
      _ ≤ v⁻¹ * (eta4 * F * (c * mu * (CG * mu) ^ m) / (m + 1).factorial) := by
        apply mul_le_mul_of_nonneg_left
        · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply mul_le_mul_of_nonneg_left (by
      rw [pow_succ]
      simpa [mul_comm] using by gcongr)
          rw [heta]
          positivity
        positivity
      _ = _ := by grind
  have ha : v⁻¹ * (3 * C6 * eta4 * Fal * (C6 * mu) ^ (M + 1) / (M + 1).factorial) ≤
      CG * (n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial) := by
    have hr := factorial_succ_energy_reduction hC6 hC6G hFal M
    have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3 * C6)
    apply le_trans (by convert hh using 1 <;> ring)
    convert mul_le_mul_of_nonneg_right haG
      (by positivity : 0 ≤ n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial) using 1 <;> ring
  have ht : v⁻¹ * (Real.exp ch * eta4 * (Bl + 1) ^ 2 * (ch * mu) ^ (D + 1) /
      (D + 1).factorial) ≤
      CG * (n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) := by
    have hr := factorial_succ_energy_reduction hch hchG
      (show 0 ≤ 1 by norm_num) D
    have hh := mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ Real.exp ch * (Bl + 1) ^ 2)
    have hab : (Bl + 1) ^ 2 ≤ (CB + 1) ^ 2 * B ^ 2 := by nlinarith
    have hk := mul_le_mul_of_nonneg_right hab
      (by positivity : 0 ≤ Real.exp ch * ch * cf ^ 4 * n * h4s *
        (CG * mu) ^ D / (D + 1).factorial)
    apply le_trans (by convert hh using 1 <;> ring)
    apply le_trans (by convert hk using 1 <;> ring)
    convert mul_le_mul_of_nonneg_right htG
      (by positivity : 0 ≤ n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) using 1 <;> ring
  have hscaled := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hv.le)
  linarith

/-- The three actual primitive local-score energy contributions. -/
def lowerSaddleRawEnergyBound (s d m θ C cf C5 C6 C7 ch Bl τM x) :=
  let η := lowerSaddleEta s d m θ C cf x
  let μ := lowerSaddleMu d m θ C x
  let N := lowerSaddleN s d m θ C τM x
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  3*(C5+C7)*η^4*μ^2*N^(-d) +
    3*C6*η^4*(Real.exp (2*τM M*M)*N^(4-d))*(C6*μ)^(M+1)/(M+1).factorial +
    Real.exp ch*η^4*(Bl+1)^2*(ch*μ)^(D+1)/(D+1).factorial

/-- Exact inverse-volume bookkeeping converts the genuine primitive
energy bound to the source's explicit seven-constant cost expression. -/
theorem lowerSaddle_raw_energy_cost
    (τM) (hx : 0 ≤ x) (hcf : 0 ≤ cf) (hCB : 0 ≤ CB)
    (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7) (hch : 0 ≤ ch)
    (hB : 1 ≤ lowerSaddleActivity s d m θ C τM x) (hBl : 0 ≤ Bl)
    (hcost : Bl ≤ CB*lowerSaddleActivity s d m θ C τM x)
    (hE : E ≤ lowerSaddleRawEnergyBound s d m θ C cf C5 C6 C7 ch Bl τM x) :
    let CG := rawCostConstant CB C5 C6 C7 cf ch
    1+Bl^2+lowerSaddleH d m θ C x^(-d)*E ≤
      CG*(lowerSaddleActivity s d m θ C τM x^2+
        lowerSaddleEnergyOne s d m θ C τM x+
        lowerSaddleEnergyTwo s d m θ C CG τM x+
        lowerSaddleEnergyThree s d m θ C CG τM x) := by
  let h := lowerSaddleH d m θ C x
  have hh : 0 < h := lowerSaddleH_positive _ _ _ _ _
  have he : lowerSaddleEta s d m θ C cf x^4 = cf^4*h^(4*s) := by
    unfold lowerSaddleEta
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le]
    ring
  have hp : h^d*h^(4*s) = h^(d+4*s) := (Real.rpow_add hh _ _).symm
  have hr := raw_energy_cost_bound (v := h^d)
    (by positivity)
    (by rfl) hx (by positivity) he hB hBl hCB hC5 hC6 hC7 hcf hch
    (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _))
    hcost _ _ hE
  rw [Real.rpow_neg hh.le] at ⊢
  have he1 : x^2*h^d*h^(4*s)*lowerSaddleN s d m θ C τM x^(-d) =
      lowerSaddleEnergyOne s d m θ C τM x := by
    grind [lowerSaddleEnergyOne]
  rw [he1] at hr
  simpa [lowerSaddleEnergyTwo, lowerSaddleEnergyThree, ← mul_assoc] using hr

/-- The actual shrunk-endpoint saddle supplies the cost bound eventually;
the only remaining variables are the genuine raw activity and energy. -/
theorem eventually_actual_lowerSaddle_raw_cost
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 ≤ cf) (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hC7 : 0 ≤ C7) (hch : 0 ≤ ch)
    (hC : 1+Real.log (rawCostConstant CB C5 C6 C7 cf ch)+
      (d^2-16*s)/(d*(d+4))*lowerSaddleTheta s d (densityIntervalExponent a b)+
      2*d*densityIntervalExponent a b/(d+4) < C) :
    ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      let B := lowerSaddleActivity s d m θ C τM x
      ∀ Bl E, 1 ≤ B → 0 ≤ Bl → Bl ≤ CB*B →
        E ≤ lowerSaddleRawEnergyBound s d m θ C cf C5 C6 C7 ch Bl τM x →
      1+Bl^2+lowerSaddleH d m θ C x^(-d)*E ≤
        3*rawCostConstant CB C5 C6 C7 cf ch*B^2 := by
  filter_upwards [eventually_actual_lowerSaddle_numeric_cost hs hd ha hab (lt_of_lt_of_le zero_lt_one (rawCostConstant_ge_one _ _ _ _ _ _)) hC,
    eventually_ge_atTop _] with x hx hx0
  dsimp at hx ⊢
  intro Bl E hB hBl hcost hE
  exact (lowerSaddle_raw_energy_cost _ hx0 hcf hCB hC5 hC6 hC7 hch hB hBl hcost hE).trans hx

/-- A true cost denominator bound yields the square of the actual saddle
risk. This is algebra, without a statistical lower-bound premise. -/
theorem lowerSaddle_cost_risk_reduction
    (τM) (hden : 0 < den) (hCG : 0 < CG) (hctr : 0 ≤ ctr)
    (hcost : den ≤ 3*CG*lowerSaddleActivity s d m θ C τM x^2) :
    ctr/(3*CG)*lowerSaddleRisk s d m θ C cf τM x^2 ≤
      ctr*lowerSaddleEta s d m θ C cf x^4/den := by
  apply le_trans _ (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ ctr*lowerSaddleEta s d m θ C cf x^4) hden hcost)
  apply le_of_eq
  unfold lowerSaddleRisk
  field_simp

section
attribute [local instance] Classical.propDecidable
def completeSaddleScoreFactor (C : ModelConstants d) (Q : LowSmoothnessTernaryConstants C) :=
  highFixedScoreDenominator C.densityLower Q.c*2^d
def completeSaddleDegreeFactor (d : ℕ) := ((d : ℝ)+8)/4+1
def completeSaddleOrdinaryConstant (C : ModelConstants d) (Q Cfr) :=
  ordinaryFineAliasFactorialConstant C.smoothness d (lowerSaddleResponseOrder C.smoothness d)
    C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleScoreFactor C Q)
def completeSaddleDefectConstant (C : ModelConstants d) (Q Cfr) :=
  completeGeometryDefectConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleScoreFactor C Q)
def completeSaddleFieldConstant (C : ModelConstants d) (Q Cfr) :=
  completeGeometryFieldConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityLower C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleC0 C) (completeSaddleScoreFactor C Q)
def completeSaddleAliasConstant (C : ModelConstants d) (Q Cfr) :=
  completeGeometryAliasConstant d (lowerSaddleResponseOrder C.smoothness d) C.densityLower C.densityUpper Cfr Q.a Q.ρ
    (completeSaddleC0 C) (completeSaddleDegreeFactor d) (completeSaddleScoreFactor C Q) (completeSaddleOrdinaryConstant C Q Cfr)
def completeSaddleExteriorConstant (C : ModelConstants d) (Q) :=
  completeGeometryExteriorConstant d (completeSaddleScoreFactor C Q)
    (highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)

def completeSaddleEnergyBudget (C : ModelConstants d) (Q Cfr cf Cω) (n : ℕ) :=
  lowerSaddleRawEnergyBound C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω cf (completeSaddleDefectConstant C Q Cfr)
    (completeSaddleAliasConstant C Q Cfr) (completeSaddleFieldConstant C Q Cfr) (completeSaddleExteriorConstant C Q)
    (completeSourceSaddleActivity C (lowerSaddleResponseOrder C.smoothness d) Cfr (spatialInterpolationLambda d) Cω n)
    (shrunkDensityExponent C.densityLower C.densityUpper) n

theorem completeSaddleDefectConstant_pos (C : ModelConstants d) (Q Cfr) :
    0 < completeSaddleDefectConstant C Q Cfr := completeGeometryDefectConstant_pos _ _ _ _ _ _ _
theorem completeSaddleAliasConstant_pos (C : ModelConstants d) (Q Cfr) :
    0 < completeSaddleAliasConstant C Q Cfr := completeGeometryAliasConstant_pos _ _ _ _ _ _ _ _ _ _ _
theorem completeSaddleFieldConstant_pos (C : ModelConstants d) (Q Cfr) :
    0 < completeSaddleFieldConstant C Q Cfr := completeGeometryFieldConstant_pos _ _ _ _ _ _ _ _ _
theorem completeSaddleExteriorConstant_pos (C : ModelConstants d) (Q) :
    0 < completeSaddleExteriorConstant C Q := zero_lt_one.trans_le ((le_max_left _ _))

theorem eventually_completeSaddleGeometry_factorial [NeZero d]
    (C : ModelConstants d) (Q) (hs : 1 < C.smoothness)
    (hd : 4*C.smoothness < d) (hcf : 0 < cf) (Cfr Cω) :
    ∀ᶠ n : ℕ in atTop,
      ∑ r ∈ Finset.range (n+1), poissonCountWeight
        (completeSaddleScoreFactor C Q*completeSaddleMu C Cω n) r *
        ∫ U, completeSaddleGeometryEnvelope C Q Cfr cf Cω n r U ∂fullSpatialPatchDesign d r ≤
          completeSaddleEnergyBudget C Q Cfr cf Cω n := by
  have hCs := ((by
    unfold completeSaddleScoreFactor highFixedScoreDenominator
    positivity [C.densityLower_pos, Q.c_pos] : 0 < completeSaddleScoreFactor C Q)).le
  have hOrdConst : 0 ≤ completeSaddleOrdinaryConstant C Q Cfr :=
    zero_le_one.trans ((aliasTailConstant_ge_one (ordinaryAliasFamilySpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _)
        hCs (by unfold ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity)))
  have hCal : 0 ≤ finePairSaddleAliasFactorialConstant d (lowerSaddleResponseOrder C.smoothness d)
      C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleC0 C) (completeSaddleDegreeFactor d)
        (3*completeSaddleScoreFactor C Q) := by
    unfold finePairSaddleAliasFactorialConstant aliasTailConstant
    have hP := finePairUniformSpatialPrefactor_nonneg d (lowerSaddleResponseOrder C.smoothness d)
      C.densityLower C.densityUpper Cfr Q.a Q.ρ (completeSaddleC0 C)
    have hI := spatialInverseFourConstant_nonneg d
    have hB := finePairAliasGeometricBase_nonneg d C.densityUpper
    positivity
  filter_upwards [eventually_completeSaddleEnergyGuards C hs hd hcf Cω,
    tendsto_natCast_atTop_atTop.eventually (eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail
      hs hd C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) Cω cf
      _ Cfr Q.a Q.ρ _ hCs),
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters C hs hd hcf
      (by norm_num : (0 : ℝ)<1) (by norm_num : (0 : ℝ)<1) Cω)] with n G hO hphysical
  let M := completeSaddleM C n
  let D := completeSaddleD C n
  let q := lowerSaddleResponseOrder C.smoothness d
  let N := completeSaddleN C Cω n
  let mu := completeSaddleMu C Cω n
  let ell := completeSaddleEll C Cω n
  let eta := completeSaddleEta C Cω cf n
  let tau := completeSaddleTau C n
  let c0 := completeSaddleC0 C
  let Cs := completeSaddleScoreFactor C Q
  let K := completeSaddleDegreeFactor d
  let R := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  let Cord := completeSaddleOrdinaryConstant C Q Cfr
  let Bl := completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  have hD := hphysical.2.1
  have hext : exteriorTau ((C.densityLower+(M : ℝ)⁻¹+(C.densityUpper-(M : ℝ)⁻¹))/
      (C.densityUpper-(M : ℝ)⁻¹-(C.densityLower+(M : ℝ)⁻¹))) = tau := by
    simpa [tau, shrunkDensityExponent, densityIntervalExponent, completeSaddleAD, completeSaddleBD] using exteriorTau_sqrt_ratio _ _ G.ad_positive G.density_interval
  have hHigher := finite_complete_higher_geometry_energy_le (by
    have h : (4 : ℝ)<d := by linarith
    have h' : 4<d := by simp_all
    omega) hD C.densityLower C.densityUpper c0 K ell N mu
    M R q Cfr Q.a Q.ρ eta Cs _ C.densityLower_pos Q.a_pos
    (by simpa [completeSaddleAD, completeSaddleBD] using G.density_interval) (hext.trans_le G.tau_le)
    (by linarith [densityIntervalExponent_pos C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)])
    (by grind [completeSaddleDegreeFactor]) hCs G.ell_one G.ell_lt_N.le rfl G.degree_multiple
    G.mu_positive G.mu_one G.mu_log G.response_taylor (by
    rw [hext]
    convert G.field_scale_square using 1 <;> ring) (hO fun _ => D)
  convert completeSourceGeometryEnvelope_factorial_from_higher (NeZero.pos d) D M R q n hD
    C.densityLower C.densityUpper c0 K ell N mu Cfr Q.a Q.ρ eta Chi Bl Cs Cord tau
    (by grind) hCs G.mu_positive.le G.mu_one
    (by simpa using G.bd_nonneg) (by simp)
    hOrdConst hCal G.tau_nonneg hHigher using 1 <;> (try dsimp [completeSaddleGeometryEnvelope, completeSaddleEnergyBudget, completeSaddleDefectConstant, completeSaddleAliasConstant, completeSaddleFieldConstant, completeSaddleExteriorConstant, lowerSaddleRawEnergyBound, M, D, q, N, mu, eta, tau, c0, Cs, K, Cord, Bl, Chi, completeSaddleM, completeSaddleD, completeSaddleN, completeSaddleMu, completeSaddleEta, completeSaddleTau, completeSaddleC0]) <;> (try unfold poissonCountWeight) <;> ring

end

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem completeSaddleGeometry_witness [NeZero d]
    (C : ModelConstants d) (Q)
    (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d) :
    ∃ Cfr0 eta0 : ℝ, 1 ≤ Cfr0 ∧ 0 < eta0 ∧
      ∀ Cfr cf, Cfr0 ≤ Cfr → 0 < cf → ∀ Cω,
      ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m theta Cω n
      let D := completeSaddleD C n
      let M := completeSaddleM C n
      let q := lowerSaddleResponseOrder C.smoothness d
      let ell := completeSaddleEll C Cω n
      let N := completeSaddleN C Cω n
      let mu := completeSaddleMu C Cω n
      let eta := completeSaddleEta C Cω cf n
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      let R := completeSourceRows C k D M q Cfr _ ell N mu
      ∃ E : ℝ, 0 ≤ E ∧
        E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf (completeSaddleDefectConstant C Q Cfr)
          (completeSaddleAliasConstant C Q Cfr) (completeSaddleFieldConstant C Q Cfr) (completeSaddleExteriorConstant C Q)
          (highRowTotalMass R.rowMass/highCenterMix C) (shrunkDensityExponent C.densityLower C.densityUpper) n ∧
        (∀ r, Integrable (completeSaddleGeometryEnvelope C Q Cfr cf Cω n r) (fullSpatialPatchDesign d r)) ∧
        (∀ r U, 0 ≤ completeSaddleGeometryEnvelope C Q Cfr cf Cω n r U) ∧
        (∀ V, |V-Q.v| ≤ Q.ρ →
          ∀ h : HighCompleteSourceHistory C k D M q Cfr (spatialInterpolationLambda d) ell N mu,
          ∀ j r x, (∀ i, x i ∈ highTorusPatch d k j) →
          selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a V eta h j) x ≤
            completeSaddleGeometryEnvelope C Q Cfr cf Cω n r (highPatchProductChart d k j x)) ∧
        highSourceSpatialSeries d k n C.densityLower Q.c (fun _j => completeSaddleGeometryEnvelope C Q Cfr cf Cω n) ≤
          (3^d : ℕ)*k^d*E := by
  obtain ⟨Cfr0,eta0,hfr0,heta0,hcap⟩ := completeSource_original_all_geometry C Q
  use Cfr0,eta0,hfr0,heta0
  intro Cfr cf hfr hcf Cω
  filter_upwards [eventually_completeSaddleGeometry_factorial C Q hs hd hcf Cfr Cω,
    (by
      filter_upwards [eventually_completeSaddleGeometry_factorial C Q hs hd hcf Cfr Cω] with n hn
      intro hk0
      simpa [(by
        let k := lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
          (highCompleteSourceSaddleTheta C) Cω n
        have hparameter : n*highFixedScoreDenominator C.densityLower Q.c*(2/k)^d =
            completeSaddleScoreFactor C Q*completeSaddleMu C Cω n :=
          high_design_factorial_parameter _
            _ (by
          unfold completeSaddleMu lowerSaddleMu lowerSaddleH k
          rw [Real.rpow_natCast,inv_pow]
          rfl)
        change highSourceSpatialSeries d k n C.densityLower Q.c _ = _
        simp [highSourceSpatialSeries, hparameter]
        unfold poissonCountWeight fullSpatialPatchDesign
        ring : highSourceSpatialSeries d (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n) n C.densityLower Q.c
        (fun _j => completeSaddleGeometryEnvelope C Q Cfr cf Cω n) =
      (3^d : ℕ)*lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n^d *
        ∑ r ∈ Finset.range (n+1), poissonCountWeight
          (completeSaddleScoreFactor C Q*completeSaddleMu C Cω n) r *
          ∫ u, completeSaddleGeometryEnvelope C Q Cfr cf Cω n r u ∂fullSpatialPatchDesign d r)] using mul_le_mul_of_nonneg_left hn (by positivity) : ∀ᶠ n : ℕ in atTop,
      ∀ hk0 : NeZero (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n),
      highSourceSpatialSeries d (lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n) n C.densityLower Q.c
        (fun _j => completeSaddleGeometryEnvelope C Q Cfr cf Cω n) ≤
      (3^d : ℕ)*lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n^d *
          completeSaddleEnergyBudget C Q Cfr cf Cω n),
    eventually_completeSaddleEnergyGuards C hs hd hcf Cω,
    completeSourceSaddle_higher_family_eventually_legal C hs hd Cω,
    tendsto_natCast_atTop_atTop.eventually (eventually_ordinaryFineAlias_saddle_guards hs hd
      C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) Cω),
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters C hs hd hcf
      heta0 (by norm_num : (0 : ℝ)<1) Cω)] with n henergy hseries G hselection GO hphysical
  dsimp
  let k := lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω n
  let D := completeSaddleD C n
  let M := completeSaddleM C n
  let q := lowerSaddleResponseOrder C.smoothness d
  let ell := completeSaddleEll C Cω n
  let N := completeSaddleN C Cω n
  let mu := completeSaddleMu C Cω n
  let eta := completeSaddleEta C Cω cf n
  let lam := spatialInterpolationLambda d
  let Rbound := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  intro hk0 horder
  have hD : 3 ≤ D := hphysical.2.1
  have hq : 2 ≤ q := le_max_left _ _
  have hfr1 : 1 ≤ Cfr := hfr0.trans hfr
  refine ⟨completeSaddleEnergyBudget C Q Cfr cf Cω n,(by
    unfold completeSaddleEnergyBudget lowerSaddleRawEnergyBound
    have h5 := (completeSaddleDefectConstant_pos C Q Cfr).le
    have h6 := (completeSaddleAliasConstant_pos C Q Cfr).le
    have h7 := (completeSaddleFieldConstant_pos C Q Cfr).le
    have hch := (completeSaddleExteriorConstant_pos C Q).le
    have hN := lowerSaddleN_positive C.smoothness d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) n
    have hmu : 0 ≤ lowerSaddleMu d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω n := by
      unfold lowerSaddleMu
      positivity [lowerSaddleH_positive d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω n]
    positivity),le_rfl,?_,?_,?_,?_⟩
  · intro r
    exact completeSaddleGeometryEnvelope_integrable C Q (by
    have h : (4 : ℝ)<d := by linarith
    have h' := by exact_mod_cast h
    omega) Cfr cf Cω n r G.ell_one G.ell_lt_N.le
  · have completeSaddleGeometryEnvelope_nonneg (r) (U : Fin r → Covariate d) : 0 ≤ completeSaddleGeometryEnvelope C Q Cfr cf Cω n r U := completeSourceGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r U
    exact completeSaddleGeometryEnvelope_nonneg
  · intro V hV h j r x hx
    have hI t ht : 1 ≤ t ∧ t ≤ Rbound :=
      ⟨by have hh := (GO.targets t ht).1; omega,(GO.targets t ht).2⟩
    have hdom := hcap k D M q hk0 horder hphysical.1 hD hq G.resolution Cfr _ ell N mu cf
      hfr G.ell_one G.ell_lt_N hcf.le hphysical.2.2.2.2.2.1 G.tau_le
      (fun j => hselection.2.1 _) (fun j => hselection.2.2 _) Rbound hI V hV j h r x hx
    have hmass := (completeSourceRows_guards C k D M q hD (by omega) G.resolution Cfr lam ell N mu
    hfr1 (lt_of_lt_of_le zero_lt_one G.ell_one) G.ell_lt_N).total_positive.le
    have hB : highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass ≤ highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass/highCenterMix C := by
      apply (le_div_iff₀ (highCenterMix_mem C).1).mpr
      exact mul_le_of_le_one_right hmass (highCenterMix_mem C).2.le
    rw [completeSourceSaddle_eta_eq C Cω cf n] at hdom
    exact hdom.trans ((by
      rcases r with _|_|_|r
      · rfl
      · rfl
      · rfl
      · change (if r+3 ≤ D then _ else (3*(highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)^2)^(r+3)*eta^4*((highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass)+1)^2) ≤
          if r+3 ≤ D then _ else (3*(highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1)^2)^(r+3)*eta^4*((highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass / highCenterMix C)+1)^2
        split_ifs
        all_goals gcongr))
  grind
end

end

/-- The exact numeric lower envelope, after the true tilted exceptional
penalty, dominates a fixed positive multiple of the manuscript's squared
scale. No statistical risk or desired-rate premise is used. -/
theorem eventually_actual_lowerSaddle_penalized_rate_square
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 < cf) (hCG : 0 < CG) (hctr : 0 < ctr)
    (hcm : 0 < cm) (hCmgf : 0 < Cmgf) (C) :
    ∃ c, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      (c*rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x)^2 ≤
      ctr/(3*CG)*lowerSaddleRisk s d m θ C cf τM x^2-
        DV^2*lowerSaddleExceptionalTail d m θ C (cm^2/(8*Cmgf)) x := by
  obtain ⟨c₀,A,hc₀,hA,hbracket⟩ := actual_lowerSaddleRisk_rate_bracket hs hd ha hab hcf C
  let α := ctr/(3*CG)
  have hα : 0 < α := by positivity
  let q := α*c₀^2/2
  have hq : 0 < q := by positivity
  have htol : 0 < q/(DV^2+1) := by positivity
  use Real.sqrt q,Real.sqrt_pos.mpr hq
  filter_upwards [hbracket,(actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero
    hs hd ha hab hcm hCmgf C).eventually (eventually_lt_nhds htol)] with x hb hx
  let S := rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
    (lowerLogPower s d) x
  let R := lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
    (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x
  have hS : 0 < S := rateScale_pos _ _ _ _
  have hlow : c₀*S ≤ R := hb.1
  have hsq : (c₀*S)^2 ≤ R^2 := by gcongr
  have hε : lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
    (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm^2/(8*Cmgf)) x ≤ q/(DV^2+1)*S^2 := by
    apply (div_le_iff₀ (by positivity)).mp
    linarith
  have hfrac : DV^2*(q/(DV^2+1)) ≤ q := by
    have he : DV^2*(q/(DV^2+1)) = DV^2*q/(DV^2+1) := by ring
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hp1 := mul_le_mul_of_nonneg_left hε (sq_nonneg DV)
  have hp2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg S)
  have hmain := mul_le_mul_of_nonneg_left hsq hα.le
  rw [mul_pow,Real.sq_sqrt hq.le]
  grind

end NearlyMinimax
