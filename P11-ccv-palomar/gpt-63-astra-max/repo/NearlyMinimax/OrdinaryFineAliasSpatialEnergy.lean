module

public import NearlyMinimax.HighCardinalRawEnvelope
public import NearlyMinimax.SourceActivitySummation

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
open Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace NearlyMinimax

/-! Full-product spatial energy for the actual all-count ordinary fine-band
alias expression. All bounds are uniform in the tuple-dependent nuisance
values; the spatial kernel is the constructed cardinal band. -/

/-- The exact raw target-r ordinary fine-band expression produced by the
finite density selector and finite response matrix action. -/
def ordinaryFineAliasRawAction {d n F : ℕ} (ad bd lam L T : ℝ) (M r q : ℕ)
    (C a V η : ℝ) (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) : ℝ :=
  densityCountCoefficient ad bd M r n *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (∏ i ∈ S, p i) * responseMatrixAction q C
        (globalCardinalBandMatrix lam L T (spatialSubsetConfiguration S U)) c
        (fun v => highResponseProduct a V η g w (fun i => highFrameFeature (U i)) v y)

/-- Genuine uniform selector-product bound at every count. -/
theorem ordinary_count_product_abs_bound {n : ℕ} {ad bd : ℝ}
    (ha : 0 < ad) (hab : ad < bd) (M r : ℕ) (hr : 1 ≤ r)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc ad bd)
    {S : Finset (Fin n)} (hS : S.card = r) :
    |densityCountCoefficient ad bd M r n * (∏ i ∈ S, p i)| ≤
      bd^n * (ordinaryDensityActivityBase ad bd)^r *
        Real.exp ((M : ℝ) * exteriorTau ((ad+bd)/(bd-ad))) := by
  have hbd := ha.trans hab
  have hcard : r ≤ n := by simpa only [hS, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hm := abs_pos.mpr (densityMargin_zero_ne ha hab)
  have hτ : 0 ≤ exteriorTau ((ad+bd)/(bd-ad)) := by
    rw [exteriorTau_sqrt_ratio ha hab]
    exact (densityIntervalExponent_pos ha hab).le
  have hprod : |∏ i ∈ S, p i| ≤ bd^r := by
    rw [Finset.abs_prod]
    apply LE.le.trans_eq (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      simpa only [abs_of_pos (ha.trans_le (hp i).1)] using (hp i).2))
    rw [Finset.prod_const, hS]
  have hcoeff :
      |densityCountCoefficient ad bd M r n| ≤
        (bd ^ (n - r) * ((bd - ad) / 4) ^ r / |densityMargin ad bd 0| ^ r) *
          Real.cosh ((M + r : ℕ) * exteriorTau ((ad + bd) / (bd - ad))) := by
    have hb : ∀ j : Fin (M + r + 1),
        |exteriorNode ad bd (M + r) j ^ (n - r) *
          densityMargin ad bd (exteriorNode ad bd (M + r) j) ^ r| ≤
        bd ^ (n - r) * ((bd - ad) / 4) ^ r := by
      intro j
      have hz := exteriorNode_mem ad bd hab.le (i := j)
      have ht := densityMargin_bounds hab _ hz
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (ha.le.trans hz.1), abs_of_nonneg ht.1]
      exact mul_le_mul (pow_le_pow_left₀ (ha.le.trans hz.1) hz.2 _)
        (pow_le_pow_left₀ ht.1 ht.2.2.2 _) (pow_nonneg ht.1 _) (pow_nonneg (ha.trans hab).le _)
    have hs : |∑ j : Fin (M + r + 1), exteriorWeight ad bd j *
        (exteriorNode ad bd (M + r) j ^ (n - r) *
          densityMargin ad bd (exteriorNode ad bd (M + r) j) ^ r)| ≤
        Real.cosh ((M + r : ℕ) * exteriorTau ((ad + bd) / (bd - ad))) *
          (bd ^ (n - r) * ((bd - ad) / 4) ^ r) := by
      trans ∑ j : Fin (M + r + 1), |exteriorWeight ad bd j| *
          (bd ^ (n - r) * ((bd - ad) / 4) ^ r)
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        bound
      rw [← Finset.sum_mul, exterior_rule_variation ha hab (by omega)]
    unfold densityCountCoefficient
    rw [abs_div, abs_pow]
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans_eq (by ring)
  have hcosh : Real.cosh ((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) ≤
      Real.exp ((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) := by
    rw [Real.cosh_eq]
    have he := Real.exp_le_exp.mpr (show -((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) ≤
      ((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) by
        have hh := mul_nonneg (Nat.cast_nonneg (M+r)) hτ
        linarith)
    linarith
  have he : Real.exp (exteriorTau ((ad+bd)/(bd-ad))) ≤
      Real.exp (1+exteriorTau ((ad+bd)/(bd-ad))) := Real.exp_le_exp.mpr (by linarith)
  have hb : (bd-ad)/4/|densityMargin ad bd 0| * Real.exp (exteriorTau ((ad+bd)/(bd-ad))) ≤
      ordinaryDensityActivityBase ad bd := by
    unfold ordinaryDensityActivityBase
    rw [abs_div, abs_of_pos hbd]
    refine (mul_le_mul (div_le_div_of_nonneg_right ?_ hm.le) he
      (Real.exp_pos _).le (div_nonneg hbd.le hm.le)).trans_eq (by ring)
    linarith
  have h1 := mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hcosh
    (show 0 ≤ (bd^(n-r)*((bd-ad)/4)^r/|densityMargin ad bd 0|^r)*bd^r by positivity)
  have hid : ((bd^(n-r)*((bd-ad)/4)^r/|densityMargin ad bd 0|^r)*bd^r)*
      Real.exp ((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) =
      bd^n * (((bd-ad)/4/|densityMargin ad bd 0|)*Real.exp (exteriorTau ((ad+bd)/(bd-ad))))^r *
        Real.exp ((M : ℝ)*exteriorTau ((ad+bd)/(bd-ad))) := by
    have heq : Real.exp ((M+r : ℕ)*exteriorTau ((ad+bd)/(bd-ad))) =
        Real.exp ((M : ℝ)*exteriorTau ((ad+bd)/(bd-ad))) *
          (Real.exp (exteriorTau ((ad+bd)/(bd-ad))))^r := by
      rw [Nat.cast_add, add_mul, Real.exp_add]
      congr 1
      simpa only [mul_comm] using Real.exp_nat_mul (exteriorTau ((ad+bd)/(bd-ad))) r
    rw [heq]
    generalize (bd-ad)/4 = J
    generalize |densityMargin ad bd 0| = H
    generalize Real.exp (exteriorTau ((ad+bd)/(bd-ad))) = X
    generalize Real.exp ((M : ℝ)*exteriorTau ((ad+bd)/(bd-ad))) = Y
    rw [mul_pow, div_pow]
    calc _ = (bd^(n-r)*bd^r) *
        (J^r/H^r) * X^r * Y := by ring
         _ = _ := by rw [← pow_add, Nat.sub_add_cancel hcard]; ring
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb r) (pow_nonneg hbd.le n))
    (Real.exp_pos ((M : ℝ)*exteriorTau ((ad+bd)/(bd-ad)))).le
  grind

section
variable {d n F M r R : ℕ} {ad bd c0 lam L T : ℝ} (haD ha : 0 < ad)
  (hshrink : ad+(M : ℝ)⁻¹ < bd-(M : ℝ)⁻¹) (htau : shrunkDensityExponent ad bd M ≤ c0)
  (hr : 1 ≤ r) (hrR : r ≤ R)

def ordinaryAliasResponseConstant (q : ℕ) (C a ρ : ℝ) : ℝ :=
  (2*C^2) * (∑ j : Fin (2*q+2), |responseWeight j|) * highSeparatedDerivativeBudget a ρ

include haD hshrink htau hr hrR in
/-- Uniform pointwise all-count response and selector control. The primitive
nuisance guards hold at this tuple; no norm bound is supplied as a premise. -/
theorem ordinaryFineAliasRawAction_abs_bound_of_chart
    {q : ℕ} (hn : 1 ≤ n) {C a V η ρ : ℝ} (hC : 1 ≤ C) (ha : 0 < a)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2)
    {U : Fin n → Covariate d} (hU : ∀ i l, |U i l| ≤ 2)
    {p g w : Fin n → ℝ}
    (hpD : ∀ i, p i ∈ Icc (ad+(M : ℝ)⁻¹) (bd-(M : ℝ)⁻¹))
    (hg : ∀ i, |g i| ≤ ρ/2) (hw : ∀ i, |w i| ≤ 1)
    {c : HighFrameIndex d F → ℝ} (hc : ∑ γ, |c γ| ≤ C⁻¹)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) {y : Fin n → Fin 3} :
    |ordinaryFineAliasRawAction (ad+(M : ℝ)⁻¹) (bd-(M : ℝ)⁻¹) lam L T M r q C a V η U p g w c y| ≤
      ((1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
        Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M)) *
      (ordinaryAliasResponseConstant q C a ρ * (n : ℝ)^2 * η^2) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          spatialMatrixL1 (globalCardinalBandMatrix (D := F) lam L T (spatialSubsetConfiguration S U)) := by
  unfold ordinaryFineAliasRawAction
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hterm (S) (hmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r) :
      |densityCountCoefficient (ad+(M : ℝ)⁻¹) (bd-(M : ℝ)⁻¹) M r n * (∏ i ∈ S, p i)| ≤
        (1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
          Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M) := by
    have ht : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hap : 0 < ad+(M : ℝ)⁻¹ := by linarith
    have he : exteriorTau (((ad+(M : ℝ)⁻¹)+(bd-(M : ℝ)⁻¹))/
        ((bd-(M : ℝ)⁻¹)-(ad+(M : ℝ)⁻¹))) = shrunkDensityExponent ad bd M := by
      rw [exteriorTau_sqrt_ratio hap hshrink]
      rfl
    have hb := ordinaryDensityActivityBase_shrunk_le haD ht hshrink htau
    have hbn : (bd-(M : ℝ)⁻¹)^n ≤ (1+bd)^n :=
      pow_le_pow_left₀ (hap.trans hshrink).le (by linarith) n
    have h := ordinary_count_product_abs_bound
      hap hshrink M r hr hpD ((fun S hS => (Finset.mem_powersetCard.mp hS).2) S hmem)
    rw [he] at h
    refine h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hbn ?_
        (pow_nonneg (by unfold ordinaryDensityActivityBase; positivity) r)
        (pow_nonneg (by linarith) n)) (Real.exp_pos _).le)
    have hbase : 0 ≤ ordinaryDensityActivityBase (ad+(M : ℝ)⁻¹) (bd-(M : ℝ)⁻¹) := by
      unfold ordinaryDensityActivityBase
      positivity
    exact (pow_le_pow_left₀ hbase (hb.trans (by linarith)) r).trans
      (pow_le_pow_right₀ (by linarith) hrR)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hmem
  have hh := mul_le_mul (hterm S hmem)
    (high_response_matrix_all_count_bound q hn
      (lt_of_lt_of_le zero_lt_one hC) ha hη hρ hηρ
      (A := globalCardinalBandMatrix (D := F) lam L T (spatialSubsetConfiguration S U)) y hc hg hw
      (fun v hv i => highFrameProfile_abs_le_one hC (hU i) hv) hp) (abs_nonneg _)
    (show 0 ≤ (1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
      Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M) by
        grind)
  simpa only [abs_mul, mul_assoc] using hh.trans_eq (by
    unfold ordinaryAliasResponseConstant highSeparatedDerivativeBudget spatialMatrixL1
    ring)

/-- Exact subset lifting of the constructed fine-band matrix envelope. -/
theorem ordinaryFineAliasKernel_sum_square_integrable_and_le
    (hd : 5 ≤ d) (hr : 2 ≤ r) {L T : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hLT : L ≤ T) :
    Integrable (fun U : Fin n → Covariate d =>
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
          (spatialSubsetConfiguration S U)))^2) (fullSpatialPatchDesign d n) ∧
    (∫ U : Fin n → Covariate d,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
          (spatialSubsetConfiguration S U)))^2 ∂fullSpatialPatchDesign d n) ≤
      (n.choose r : ℝ)^2 * (2 : ℝ)^(d*(n-r)) *
        ((r : ℝ)^2*(2 : ℝ)^d*cardinalBandSquareBudget d r L) := by
  let f := fun (S : Finset (Fin n)) (V : Fin S.card → Covariate d) =>
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T V)
  have hf (S : Finset (Fin n)) : Measurable (f S) := by
    unfold f spatialMatrixL1
    exact Finset.measurable_sum _ (fun γ _ => Finset.measurable_sum _
      (fun δ _ => (integrated_cardinal_band_continuous (spatialInterpolationLambda d) hL hT γ δ).measurable.abs))
  have hs (S) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r) :=
    (Finset.mem_powersetCard.mp hS).2
  have hi (S) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r) :
      Integrable (fun V => f S V^2) (fullSpatialPatchDesign d S.card) :=
    globalCardinalBandMatrix_square_integrable hd (by simp [*]) hL hT hLT
  constructor
  · simpa only [f, abs_of_nonneg (spatial_matrix_l1_nonnegative)] using finite_sum_abs_square_integrable
          (f := fun S U => f S (spatialSubsetConfiguration S U))
          (fun S _ => (hf S).comp (spatialSubsetConfiguration_measurable))
          (fun S hS => spatial_subset_square_integrable_enumerated (hi S hS))
  · exact spatial_subset_sum_square_integral_le f (fun S _ => hf S) hi
      (fun S hS => by
        have h := globalCardinalBandMatrix_square_integral_le (D := F) hd
          (show 2 ≤ S.card by rw [hs S hS]; exact hr) hL hT hLT
        grind)

def ordinaryFineAliasSpatialBudget (d n M r R q : ℕ) (ad bd c0 C a ρ η L : ℝ) : ℝ :=
  (((1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
      Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M)) *
    (ordinaryAliasResponseConstant q C a ρ * (n : ℝ)^2 * η^2))^2 *
      ((n.choose r : ℝ)^2 * (2 : ℝ)^(d*(n-r)) *
        ((r : ℝ)^2*(2 : ℝ)^d*cardinalBandSquareBudget d r L))

end

section
variable (d q R : ℕ) (ad bd c0 C a rho ρ : ℝ)

def ordinaryAliasSpatialPrefactor : ℝ :=
  ((1+uniformOrdinaryDensityActivityBase ad bd c0)^R)^2 *
    (ordinaryAliasResponseConstant q C a ρ)^2 * lowerAliasSpatialA d R

def ordinaryAliasSpatialCountBase : ℝ :=
  64*(2 : ℝ)^d*(1+bd)^2

def ordinaryAliasSpatialResponseBase : ℝ :=
  3*ordinaryAliasSpatialCountBase d bd

theorem ordinaryAliasSpatialPrefactor_nonneg :
    0 ≤ ordinaryAliasSpatialPrefactor d q R ad bd c0 C a ρ := by
  unfold ordinaryAliasSpatialPrefactor
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by
      unfold lowerAliasSpatialA
      have := cardinalBandDimensionConstant_nonneg d
      positivity)

/-- Genuine cardinal-band integration and elementary count factors give the
source alias scale, with constants fixed before M,n or nuisance values. -/
theorem ordinaryFineAliasSpatialBudget_source_scale_le {d n M r R : ℕ}
    (hd : 5 ≤ d) (hrR : r ≤ R) {ad bd c0 C a ρ η D K N : ℝ}
    (hbd : 0 ≤ bd) (hD : 0 ≤ D) (hK : 0 ≤ K) (hc0 : 0 ≤ c0)
    (hDK : D ≤ K*M) (hN : 0 < N) (hell : 1 ≤ N*Real.exp (-c0*D))
    (hH : Real.log (1+Real.log N) ≤ M) {q : ℕ} :
    ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a ρ η (N*Real.exp (-c0*D)) ≤
      ordinaryAliasSpatialPrefactor d q R ad bd c0 C a ρ *
        η^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
          Real.exp (lowerAliasSpatialL d R c0 K*M) * (ordinaryAliasSpatialCountBase d bd)^n := by
  let M' := ↑M
  have hkernel :
      (r : ℝ)^2 * (2 : ℝ)^d * cardinalBandSquareBudget d r (N*Real.exp (-c0*D)) ≤
        lowerAliasSpatialA d R * N^(4-(d : ℝ)) * Real.exp (lowerAliasSpatialL d R c0 K * M') := by
    have hC := cardinalBandDimensionConstant_nonneg d
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
    have he1 : Real.exp (-c0*D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hellN : N*Real.exp (-c0*D) ≤ N := by nlinarith
    have hN1 := hell.trans hellN
    have hHp : 0 < 1+Real.log N := by linarith [Real.log_nonneg hN1]
    have hlog :=
      add_le_add_right (Real.log_le_log (by positivity) hellN) 1
    have hlog0 : 0 ≤ 1+Real.log (N*Real.exp (-c0*D)) := by bound
    have hHexp : 1+Real.log N ≤ Real.exp M' := by
      simpa only [Real.exp_log hHp] using Real.exp_le_exp.mpr hH
    have hexp1 := Real.one_le_exp_iff.mpr (Nat.cast_nonneg M)
    have hCpower : (cardinalBandDimensionConstant d)^(r-1) ≤ (1+cardinalBandDimensionConstant d)^R :=
      (pow_le_pow_left₀ hC (by linarith) (r-1)).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hr2 : (r : ℝ)^2 ≤ (R : ℝ)^2 := by gcongr
    have hscale : (N*Real.exp (-c0*D))^(4-(d : ℝ)) ≤
        N^(4-(d : ℝ)) * Real.exp ((c0*K*((d : ℝ)-4))*M') := by
      rw [Real.mul_rpow hN.le (Real.exp_pos _).le, ← Real.exp_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN.le _)
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul_of_nonneg_left hDK (show 0 ≤ c0*((d : ℝ)-4) by positivity)
      nlinarith
    have hbound := mul_le_mul (mul_le_mul (mul_le_mul hr2 (le_refl ((2 : ℝ)^d)) (by positivity) (sq_nonneg _))
        hCpower (by positivity) (by positivity))
      (mul_le_mul hscale (by
          calc
            _ ≤ (Real.exp M')^(r-2) := pow_le_pow_left₀ hlog0 (hlog.trans hHexp) _
            _ ≤ (Real.exp M')^R := pow_le_pow_right₀ hexp1 (by omega)
            _ = _ := (Real.exp_nat_mul M' R).symm) (by positivity) (by positivity)) (by positivity) (by positivity)
    unfold cardinalBandSquareBudget cardinalBandDimensionConstant at hbound
    calc
      _ = ((r : ℝ)^2 * (2 : ℝ)^d * (cardinalBandDimensionConstant d)^(r-1)) *
          ((N*Real.exp (-c0*D))^(4-(d : ℝ)) * (1+Real.log (N*Real.exp (-c0*D)))^(r-2)) := by
        unfold cardinalBandSquareBudget cardinalBandDimensionConstant
        ring
      _ ≤ _ := hbound
      _ = _ := by
        unfold lowerAliasSpatialA lowerAliasSpatialL cardinalBandDimensionConstant
        rw [show Real.exp ((c0*K*((d : ℝ)-4)+(R : ℝ))*M') =
          Real.exp ((c0*K*((d : ℝ)-4))*M') * Real.exp ((R : ℝ)*M') by rw [← Real.exp_add]; ring]
        ring
  have hcount :
      ((1+bd)^n)^2 * (n : ℝ)^4 * (n.choose r : ℝ)^2 * (2 : ℝ)^(d*(n-r)) ≤
        (64*(2 : ℝ)^d*(1+bd)^2)^n := by
    have hn : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hc : (n.choose r : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n r
    have hn4 : (n : ℝ)^4 ≤ (16 : ℝ)^n := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 4
      convert h using 1 <;> rw [← pow_mul, Nat.mul_comm n 4, pow_mul] <;> norm_num
    have hc2 : (n.choose r : ℝ)^2 ≤ (4 : ℝ)^n := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      convert h using 1 <;> rw [← pow_mul, Nat.mul_comm n 2, pow_mul] <;> norm_num
    have hv : (2 : ℝ)^(d*(n-r)) ≤ ((2 : ℝ)^d)^n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d (Nat.sub_le n r))
    have h := mul_le_mul (mul_le_mul (mul_le_mul (le_refl (((1+bd)^n)^2)) hn4
        (by positivity) (by positivity)) hc2 (by positivity) (by positivity)) hv (by positivity) (by positivity)
    apply h.trans_eq
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    ring
  let P := ((1+uniformOrdinaryDensityActivityBase ad bd c0)^R)^2 *
    (ordinaryAliasResponseConstant q C a ρ)^2 * η^4 * Real.exp (2*shrunkDensityExponent ad bd M*M)
  have hP : 0 ≤ P := by positivity
  have he : (Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M))^2 =
      Real.exp (2*shrunkDensityExponent ad bd M*M) := by
    rw [← Real.exp_nat_mul]
    ring
  have hid : ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a ρ η (N*Real.exp (-c0*D)) =
      P * (((1+bd)^n)^2 * (n : ℝ)^4 * (n.choose r : ℝ)^2 * (2 : ℝ)^(d*(n-r))) *
        ((r : ℝ)^2*(2 : ℝ)^d*cardinalBandSquareBudget d r (N*Real.exp (-c0*D))) := by
    unfold ordinaryFineAliasSpatialBudget P
    grind
  rw [hid]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hcount hP) hkernel (by
      unfold cardinalBandSquareBudget
      have := cardinalBandDimensionConstant_nonneg d
      bound) (by positivity)
  exact hh.trans_eq (by unfold P ordinaryAliasSpatialPrefactor ordinaryAliasSpatialCountBase; ring)

/-! Finite aggregation of the genuine all-count ordinary fine aliases.
The source's actual target scales and rounded saddle supply the guards. -/

def ordinaryFineAliasTargetSet (D : ℕ) (L N mu : ℝ) : Finset ℕ :=
  (Finset.range (D+1)).filter (fun r => 3 ≤ r ∧ L < higherBandTargetScale d r N mu)

def ordinaryFineAliasFamilyRawAction {d n F : ℕ} (I : Finset ℕ)
    (ad bd lam L : ℝ) (T : ℕ → ℝ) (M q : ℕ) (C a V eta : ℝ)
    (U : Fin n → Covariate d) (p g w : Fin n → ℝ)
    (c : HighFrameIndex d F → ℝ) (y : Fin n → Fin 3) : ℝ :=
  ∑ r ∈ I, ordinaryFineAliasRawAction ad bd lam L (T r) M r q C a V eta U p g w c y

def ordinaryAliasFamilySpatialPrefactor : ℝ :=
  ((R+1 : ℕ) : ℝ)^2 * ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho

theorem ordinaryAliasFamilySpatialPrefactor_nonneg :
    0 ≤ ordinaryAliasFamilySpatialPrefactor d q R ad bd c0 C a rho :=
  mul_nonneg (sq_nonneg _) (ordinaryAliasSpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _)

end

/-- Numerical guards for the actual canonical fine-alias scale. -/
structure OrdinaryFineAliasSaddleGuards (s : ℝ) (d : ℕ) (ad bd Cw x : ℝ) : Prop where
  dimension : 5 ≤ d
  shrunkInterval : ad+(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹ <
    bd-(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)⁻¹
  exponent : shrunkDensityExponent ad bd
    (lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x) ≤ densityIntervalExponent ad bd+1
  degree : (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ) ≤
    (((d : ℝ)+8)/4+1)*(lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x : ℝ)
  cutoff : 1 ≤ lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd+1)
    (shrunkDensityExponent ad bd) x
  logarithm : Real.log (1+Real.log (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
    (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)) ≤
      lowerSaddleM (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x
  targets : ∀ r ∈ ordinaryFineAliasTargetSet d
    (lowerSaddleD d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd)) x)
    (lowerAliasCutoff s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (densityIntervalExponent ad bd+1)
      (shrunkDensityExponent ad bd) x)
    (lowerSaddleN s d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw (shrunkDensityExponent ad bd) x)
    (lowerSaddleMu d (lowerSaddleCoefficient s d (densityIntervalExponent ad bd))
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) Cw x),
    2 ≤ r ∧ r ≤ lowerAliasFineTargetBound d
      (lowerSaddleTheta s d (densityIntervalExponent ad bd)) (densityIntervalExponent ad bd+1)

/-- All guards come from the canonical rounded saddle and actual shrunk
endpoints, with a fixed number of fine targets before count/spatial tuples. -/
theorem eventually_ordinaryFineAlias_saddle_guards {s ad bd : ℝ} {d : ℕ}
    (hs : 1 < s) (hd : 4*s < (d : ℝ)) (haD : 0 < ad) (hab : ad < bd) (Cw : ℝ) :
    ∀ᶠ x in atTop, OrdinaryFineAliasSaddleGuards s d ad bd Cw x := by
  let tau := densityIntervalExponent ad bd
  have hm := lowerSaddleCoefficient_pos hs hd (densityIntervalExponent_pos haD hab)
  have hM := lowerSaddleM_tendsto_atTop hm
  have hsmall := hM.inv_tendsto_atTop.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<(bd-ad)/2))
  filter_upwards [actual_lowerAlias_hierarchy hs hd haD hab (Cact := 1) (Cs := 1)
      (by norm_num) (by norm_num) Cw,
    hM.eventually (eventually_ge_atTop (1 : ℝ)), hsmall] with x hh hM1 hsmall
  simp only [Pi.inv_apply] at hsmall
  rcases hh with ⟨hell,hτ,_hbase,hlog,_hgap,_hq21,_hq1,_hDq,_hco,_hsingle,_hRM,hactive⟩
  have hd0 : (0 : ℝ)<d := by linarith
  refine ⟨by
      have h : (4 : ℝ)<d := by linarith
      have h' : 4<d := by exact_mod_cast h
      omega, by linarith,
    hτ, by
      let d := ↑d
      let m := lowerSaddleCoefficient s (↑d) (densityIntervalExponent ad bd)
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ (d+8)/4*(lowerSaddleM m x : ℝ) by positivity)
      change (lowerSaddleD d m x : ℝ) < (d+8)/4*(lowerSaddleM m x : ℝ)+1 at hceil
      nlinarith, hell.le, hlog, ?_⟩
  intro r hr
  have hrmem := (Finset.mem_filter.mp hr).2
  refine ⟨by omega, hactive r ?_⟩
  exact hrmem.2

/-! Deterministic response-summed square envelopes for ordinary fine aliases.
They depend only on actual geometric matrix kernels and fixed scalar data,
never on the density/regression/window/coefficient nuisance values. -/

def ordinaryFineAliasAmplitudeFactor (n M R q : ℕ) (ad bd c0 C a rho eta : ℝ) : ℝ :=
  ((1+bd)^n * (1+uniformOrdinaryDensityActivityBase ad bd c0)^R *
    Real.exp ((M : ℝ)*shrunkDensityExponent ad bd M)) *
      (ordinaryAliasResponseConstant q C a rho * (n : ℝ)^2 * eta^2)

def ordinaryFineAliasGeometryKernel {d n F : ℕ} (r : ℕ) (L T : ℝ)
    (U : Fin n → Covariate d) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    spatialMatrixL1 (globalCardinalBandMatrix (D := F) (spatialInterpolationLambda d) L T
      (spatialSubsetConfiguration S U))

section
variable {d n F : ℕ} (I : Finset ℕ) (M R q : ℕ) (ad bd c0 C a rho eta L : ℝ) (T : ℕ → ℝ)
  (U : Fin n → Covariate d)

/-- Sum the actual geometric bands before squaring. This is the genuine
triangle/Cauchy envelope for the sum of fine signed-row actions. -/
def ordinaryFineAliasFamilyResponseSquareEnvelope : ℝ :=
  (3 : ℝ)^n *
    (∑ r ∈ I, ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := F) r L (T r) U)^2

theorem ordinaryFineAliasFamilyResponseSquareEnvelope_nonneg :
    0 ≤ ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) I M R q ad bd c0 C a rho eta L T U := by
  unfold ordinaryFineAliasFamilyResponseSquareEnvelope
  positivity

theorem ordinaryFineAliasGeometryKernel_measurable (r : ℕ) {L T : ℝ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) :
    Measurable (ordinaryFineAliasGeometryKernel (d := d) (n := n) (F := F) r L T) := by
  unfold ordinaryFineAliasGeometryKernel spatialMatrixL1
  exact Finset.measurable_sum _ (fun S _ => Finset.measurable_sum _
    (fun gamma _ => Finset.measurable_sum _ (fun beta _ =>
      ((integrated_cardinal_band_continuous (spatialInterpolationLambda d) hL hT gamma beta).measurable.abs).comp
        (spatialSubsetConfiguration_measurable))))

end

section
variable {d n F M R : ℕ} (hd : 5 ≤ d) {I : Finset ℕ}

include hd

/-- True integrability and geometric scale for the response-summed family
envelope itself; independent of every nuisance field and chart inverse. -/
theorem ordinaryFineAliasFamilyResponseSquareEnvelope_integrable_and_scale_le
    (hI : ∀ r ∈ I, 2 ≤ r ∧ r ≤ R)
    {ad bd c0 C a rho eta D K N : ℝ} (hbd : 0 ≤ bd)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hc0 : 0 ≤ c0) (hDK : D ≤ K*M)
    (hN : 0 < N) (hell : 1 ≤ N*Real.exp (-c0*D))
    (hH : Real.log (1+Real.log N) ≤ M) {T : ℕ → ℝ}
    (hLT : ∀ r ∈ I, N*Real.exp (-c0*D) ≤ T r) {q : ℕ} :
    Integrable (ordinaryFineAliasFamilyResponseSquareEnvelope (d := d) (n := n) (F := F)
      I M R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) T) (fullSpatialPatchDesign d n) ∧
    (∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := F)
      I M R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) T U ∂fullSpatialPatchDesign d n) ≤
      ordinaryAliasFamilySpatialPrefactor d q R ad bd c0 C a rho *
        eta^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
          Real.exp (lowerAliasSpatialL d R c0 K*M) * (ordinaryAliasSpatialResponseBase d bd)^n := by
  let f := fun r (U : Fin n → Covariate d) =>
    ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta *
      ordinaryFineAliasGeometryKernel (F := F) r (N*Real.exp (-c0*D)) (T r) U
  let B := ordinaryAliasSpatialPrefactor d q R ad bd c0 C a rho *
    eta^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ)) *
      Real.exp (lowerAliasSpatialL d R c0 K*M) * (ordinaryAliasSpatialCountBase d bd)^n
  have hm (r) (hr : r ∈ I) : Measurable (f r) :=
    (ordinaryFineAliasGeometryKernel_measurable r hell (hell.trans (hLT r hr))).const_mul _
  have hk (r) (hr : r ∈ I) := ordinaryFineAliasKernel_sum_square_integrable_and_le (F := F) (n := n)
    hd (hI r hr).1 hell (hell.trans (hLT r hr)) (hLT r hr)
  have hi (r) (hr : r ∈ I) : Integrable (fun U => f r U^2) (fullSpatialPatchDesign d n) := by
    convert (hk r hr).1.const_mul ((ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta)^2) using 1
    funext U
    dsimp [f, ordinaryFineAliasGeometryKernel]
    ring
  have hb (r) (hr : r ∈ I) : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) ≤ B := by
    have h : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) ≤
        ordinaryFineAliasSpatialBudget d n M r R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) := by
      have hid : (∫ U, f r U^2 ∂fullSpatialPatchDesign d n) =
          (ordinaryFineAliasAmplitudeFactor n M R q ad bd c0 C a rho eta)^2 *
            (∫ U, (ordinaryFineAliasGeometryKernel (F := F) r (N*Real.exp (-c0*D)) (T r) U)^2
              ∂fullSpatialPatchDesign d n) := by
        rw [← integral_const_mul]
        grind
      rw [hid]
      exact (mul_le_mul_of_nonneg_left (hk r hr).2 (sq_nonneg _)).trans_eq (rfl)
    exact h.trans (ordinaryFineAliasSpatialBudget_source_scale_le hd (hI r hr).2 hbd hD hK hc0
      hDK hN hell hH)
  have hs : Integrable (fun U => (∑ r ∈ I, f r U)^2) (fullSpatialPatchDesign d n) := by
    have hupper : ∀ U, (∑ r ∈ I, f r U)^2 ≤ (∑ r ∈ I, |f r U|)^2 := by
      intro U
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr (Finset.abs_sum_le_sum_abs (fun r => f r U) I)
    exact (finite_sum_abs_square_integrable hm hi).mono' ((Finset.measurable_sum I hm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun U => by simp [*]))
  have hcard : (I.card : ℝ)^2 ≤ ((R+1 : ℕ) : ℝ)^2 := by
    have hsub : I ⊆ Finset.range (R+1) := fun r hr => Finset.mem_range.mpr (by have := (hI r hr).2; omega)
    have h := Finset.card_le_card hsub
    rw [Finset.card_range] at h
    gcongr
  have hsum := (finite_sum_square_integral_le hm hi hb).trans
    (mul_le_mul_of_nonneg_right hcard (by
        dsimp [B]
        have := ordinaryAliasSpatialPrefactor_nonneg d q R ad bd c0 C a rho
        unfold ordinaryAliasSpatialCountBase
        positivity))
  refine ⟨hs.const_mul ((3 : ℝ)^n), ?_⟩
  rw [show (∫ U, ordinaryFineAliasFamilyResponseSquareEnvelope (F := F)
      I M R q ad bd c0 C a rho eta (N*Real.exp (-c0*D)) T U ∂fullSpatialPatchDesign d n) =
      (3 : ℝ)^n * (∫ U, (∑ r ∈ I, f r U)^2 ∂fullSpatialPatchDesign d n) by
    rw [← integral_const_mul]; rfl]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (3 : ℝ)^n)).trans_eq (by
    unfold B ordinaryAliasFamilySpatialPrefactor ordinaryAliasSpatialResponseBase
    ring)

end

/-! The actual response-summed ordinary fine-alias factorial tail at the
paper's canonical rounded saddle. The fixed exp(L M) changes only the
factorial-tail constant and never the source activity exponent. -/

section
variable (s : ℝ) (d q : ℕ) (ad bd Cw cf C a rho : ℝ)

def ordinaryFineAliasSaddleCoefficient : ℝ :=
  lowerSaddleCoefficient s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTheta : ℝ :=
  lowerSaddleTheta s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTargetBound : ℕ :=
  lowerAliasFineTargetBound d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd+1)

def ordinaryFineAliasSaddleTailPrefactor : ℝ :=
  ordinaryAliasFamilySpatialPrefactor d q (ordinaryFineAliasSaddleTargetBound s d ad bd)
    ad bd (densityIntervalExponent ad bd+1) C a rho

def ordinaryFineAliasSaddleTailExponent : ℝ :=
  lowerAliasSpatialFixedL d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd+1)

/-- Chosen once before the sample size, observation count, frame degree or
any nuisance tuple. -/
def ordinaryFineAliasFactorialConstant (Csharp : ℝ) : ℝ :=
  aliasTailConstant (ordinaryFineAliasSaddleTailPrefactor s d q ad bd C a rho)
    Csharp (ordinaryAliasSpatialResponseBase d bd) (ordinaryFineAliasSaddleTailExponent s d ad bd)

/-! Canonical rounded-saddle deterministic ordinary-alias envelope and its
actual spatial/factorial moments. No nuisance functions or chart inverses
occur in this universal geometry envelope. -/

def ordinaryFineAliasSaddleGeometryEnvelope (x : ℝ) (n F : ℕ) (U : Fin n → Covariate d) : ℝ :=
  let m := ordinaryFineAliasSaddleCoefficient s d ad bd
  let theta := ordinaryFineAliasSaddleTheta s d ad bd
  let c0 := densityIntervalExponent ad bd+1
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
  let mu := lowerSaddleMu d m theta Cw x
  let L := lowerAliasCutoff s d m theta Cw c0 (shrunkDensityExponent ad bd) x
  let R := ordinaryFineAliasSaddleTargetBound s d ad bd
  let eta := lowerSaddleEta s d m theta Cw cf x
  ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) (ordinaryFineAliasTargetSet d D L N mu)
    M R q ad bd c0 C a rho eta L (fun r => higherBandTargetScale d r N mu) U

end

variable {s ad bd : ℝ} {d : ℕ} (hs : 1 < s) (hd : 4*s < (d : ℝ)) (haD : 0 < ad)
  (hab : ad < bd) (Cw cf : ℝ) (q : ℕ) (C a rho : ℝ)
include hs hd haD hab

/-- True universal Q^n envelope moment, at all counts and frame degrees.
The fixed constant is chosen before x, n, F or nuisance data. -/
theorem eventually_ordinaryFineAliasSaddleGeometryEnvelope_integrable_and_scale_le :
    ∀ᶠ x in atTop, ∀ (n F : ℕ),
      Integrable (ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n F)
        (fullSpatialPatchDesign d n) ∧
      (∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n F U
        ∂fullSpatialPatchDesign d n) ≤
        ordinaryFineAliasSaddleTailPrefactor s d q ad bd C a rho *
          (lowerSaddleEta s d (ordinaryFineAliasSaddleCoefficient s d ad bd)
            (ordinaryFineAliasSaddleTheta s d ad bd) Cw cf x)^4 *
          Real.exp (2*shrunkDensityExponent ad bd
            (lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x)*
            (lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x)) *
          (lowerSaddleN s d (ordinaryFineAliasSaddleCoefficient s d ad bd)
            (ordinaryFineAliasSaddleTheta s d ad bd) Cw (shrunkDensityExponent ad bd) x)^(4-(d : ℝ)) *
          Real.exp (ordinaryFineAliasSaddleTailExponent s d ad bd*
            (lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x)) *
          (ordinaryAliasSpatialResponseBase d bd)^n := by
  filter_upwards [eventually_ordinaryFineAlias_saddle_guards hs hd haD hab Cw] with x G
  intro n F
  exact ordinaryFineAliasFamilyResponseSquareEnvelope_integrable_and_scale_le G.dimension G.targets (haD.trans hab).le (Nat.cast_nonneg _) (by positivity)
    (by linarith [densityIntervalExponent_pos haD hab]) G.degree (lowerSaddleN_positive _ _ _ _ _ _ _)
    G.cutoff G.logarithm (fun r hr => (Finset.mem_filter.mp hr).2.2.le)

end NearlyMinimax
