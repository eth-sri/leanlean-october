module

public import NearlyMinimax.MomentRules

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Polynomial Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! The genuine finite density-mark operator used by the high-smoothness
lower bound. Tensor derivative marks are proved to extract the square-free
coefficient, and exterior marks produce the count selector. -/

section
variable (r : ℕ) {D : ℕ} (hD : 1 ≤ D)

def densityDerivativeWeight (j : Fin (derivativeOrder D + 1)) : ℝ :=
  lobattoDerivativeWeight j

/-- The exponent selected by one first-derivative mark in every coordinate. -/
def densityUnitExponent : Fin r →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun _ => 1) (by simp)

@[simp] theorem densityUnitExponent_apply (i : Fin r) :
    densityUnitExponent r i = 1 := rfl

@[simp] theorem densityUnitExponent_degree :
    (densityUnitExponent r).degree = r := by
  simp [Finsupp.degree_eq_sum]

variable (D) {r}

/-- Actual product of the finite Chebyshev derivative marks. -/
def densityDerivativeAction (f : (Fin r → ℝ) → ℝ) : ℝ :=
  ∑ h : Fin r → Fin (derivativeOrder D + 1),
    (∏ l, densityDerivativeWeight (h l)) *
      f (fun l => lobattoNode (derivativeOrder D) (h l))

include hD

theorem derivative_rule_monomial {k : ℕ} (hk : k ≤ D) :
    (∑ j : Fin (derivativeOrder D + 1),
      densityDerivativeWeight j *
        lobattoNode (derivativeOrder D) j ^ k) = if k = 1 then 1 else 0 := by
  have hp : (X ^ k : ℝ[X]).degree ≤ D := by
    simp [*]
  have h :
      (∑ i : Fin (derivativeOrder D + 1),
        lobattoDerivativeWeight i * (X ^ k).eval (lobattoNode (derivativeOrder D) i)) =
        (X ^ k).derivative.eval 0 := by
    apply lobatto_derivative_rule_exact_extra
    exact hp.trans (by exact_mod_cast (derivativeOrder_bounds D hD).2)
  simpa [densityDerivativeWeight, ← coeff_zero_eq_eval_zero, coeff_derivative,
    coeff_X_pow, eq_comm] using h

/-- Tensor exactness follows from the proved one-variable moments, without
an assumed mixed-derivative or interpolation identity. -/
theorem densityDerivativeAction_polynomial
    (P : MvPolynomial (Fin r) ℝ)
    (hP : ∀ d ∈ P.support, ∀ l, d l ≤ D) :
    densityDerivativeAction D (fun ε => MvPolynomial.eval ε P) =
      P.coeff (densityUnitExponent r) := by
  unfold densityDerivativeAction
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  have hm (d : Fin r →₀ ℕ) :
      (∑ h : Fin r → Fin (derivativeOrder D + 1),
        (∏ l, densityDerivativeWeight (h l)) *
          (P.coeff d * ∏ l, lobattoNode (derivativeOrder D) (h l) ^ d l)) =
        P.coeff d *
          ∑ h : Fin r → Fin (derivativeOrder D + 1),
            (∏ l, densityDerivativeWeight (h l)) *
              ∏ l, lobattoNode (derivativeOrder D) (h l) ^ d l := by
    rw [Finset.mul_sum]
    grind
  simp_rw [hm]
  have he (d : Fin r →₀ ℕ) (hd : d ∈ P.support) :
      densityDerivativeAction D (fun ε => ∏ l, ε l ^ d l) =
        if d = densityUnitExponent r then 1 else 0 := by
    unfold densityDerivativeAction
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (l : Fin r) (j : Fin (derivativeOrder D + 1)) =>
      densityDerivativeWeight j * lobattoNode (derivativeOrder D) j ^ d l)]
    simp_rw [derivative_rule_monomial D hD ((hP d hd) _)]
    by_cases he : d = densityUnitExponent r
    · subst d
      simp
    · rw [if_neg he]
      obtain ⟨l, hl⟩ : ∃ l, d l ≠ 1 := by
        by_contra hn
        apply he
        ext l
        simpa using not_exists.mp hn l
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp [hl]
  trans ∑ d ∈ P.support, P.coeff d * (if d = densityUnitExponent r then 1 else 0)
  · apply Finset.sum_congr rfl
    solve_by_elim
  simp [Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  solve_by_elim

end

section
variable {ι : Type*} {r : ℕ} (B : ι → Fin r → ℝ) (i : ι)

/-- Each mark acts on one affine density factor. -/
def densityModulationPolynomial : MvPolynomial (Fin r) ℝ :=
  ∑ l, MvPolynomial.C (B i l) * MvPolynomial.X l

theorem densityModulationPolynomial_homogeneous :
    (densityModulationPolynomial B i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro l _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

end

section
variable (a b : ℝ) (ha : 0 < a) (hab : a < b) {ι : Type*} [DecidableEq ι] (S : Finset ι)
  {r D : ℕ} (hD : 1 ≤ D) (hSD : S.card ≤ D) (z t : ℝ) (p : ι → ℝ) (B : ι → Fin r → ℝ)

/-- The product of the incoming densities after their affine mark reset. -/
def densityResetPolynomial : MvPolynomial (Fin r) ℝ :=
  ∏ i ∈ S, (MvPolynomial.C z + MvPolynomial.C (t * p i) *
    densityModulationPolynomial B i)

include hD hSD in
theorem density_derivative_product_exact :
    densityDerivativeAction D (fun ε => ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l)) =
      z ^ (S.card - r) * t ^ r *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r) := by
  have hf : (fun ε => ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l)) =
      (fun ε => MvPolynomial.eval ε (densityResetPolynomial S z t p B)) := by
    funext ε
    have densityResetPolynomial_eval :
        MvPolynomial.eval ε (densityResetPolynomial S z t p B) =
          ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l) := by
      simp only [densityResetPolynomial, map_prod, map_add, map_mul,
        MvPolynomial.eval_C, densityModulationPolynomial, map_sum, MvPolynomial.eval_X]
      grind
    exact densityResetPolynomial_eval.symm
  rw [hf, densityDerivativeAction_polynomial D hD]
  · classical
    unfold densityResetPolynomial
    simp_rw [add_comm (MvPolynomial.C z)]
    rw [Finset.prod_add]
    simp only [MvPolynomial.coeff_sum]
    have he (U : Finset ι) (hU : U ∈ S.powerset) :
        ((∏ i ∈ U, MvPolynomial.C (t * p i) * densityModulationPolynomial B i) *
          ∏ i ∈ S \ U, MvPolynomial.C z).coeff (densityUnitExponent r) =
        z ^ (S \ U).card * t ^ U.card * (∏ i ∈ U, p i) *
          (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r) := by
      rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod,
        mul_comm, mul_assoc, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul]
      simp only [Finset.prod_const, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl he]
    have hz (U : Finset ι) (hU : U ∈ S.powerset) :
        z ^ (S \ U).card * t ^ U.card * (∏ i ∈ U, p i) *
          (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r) =
        if U.card = r then
          z ^ (S.card - r) * t ^ r * ((∏ i ∈ U, p i) *
            (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r))
        else 0 := by
      by_cases hc : U.card = r
      · grind
      · rw [if_neg hc]
        have hzero := (MvPolynomial.IsHomogeneous.prod U
            (fun i => densityModulationPolynomial B i) (fun _ => 1)
            (fun i _ => densityModulationPolynomial_homogeneous B i)).coeff_eq_zero (d := densityUnitExponent r) (by simpa using Ne.symm hc)
        simp [*]
    rw [Finset.sum_congr rfl hz,
        ← Finset.sum_filter, ← Finset.powersetCard_eq_filter, ← Finset.mul_sum]
  · intro d hd l
    have densityResetPolynomial_totalDegree :
        (densityResetPolynomial S z t p B).totalDegree ≤ S.card := by
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      trans ∑ _i ∈ S, 1
      · apply Finset.sum_le_sum
        intro i _
        apply (MvPolynomial.totalDegree_add _ _).trans
        apply max_le
        · simp
        · have h := (densityModulationPolynomial_homogeneous B i).C_mul (t * p i)
          exact h.totalDegree_le
      simp
    exact (MvPolynomial.le_degreeOf_of_mem_support l hd).trans
      ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
        (densityResetPolynomial_totalDegree.trans hSD))

/-- The quadratic density-interval margin in the manuscript. -/
def densityMargin : ℝ := (z - a) * (b - z) / (b - a)

include hab

variable {a b}

theorem densityMargin_bounds (hz : z ∈ Icc a b) :
    0 ≤ densityMargin a b z ∧ densityMargin a b z ≤ z - a ∧
      densityMargin a b z ≤ b - z ∧ densityMargin a b z ≤ (b - a) / 4 := by
  have hba := sub_pos.mpr hab
  have hn := sub_nonneg.mpr hz.1
  have hm := sub_nonneg.mpr hz.2
  dsimp [densityMargin]
  refine ⟨div_nonneg (mul_nonneg hn hm) hba.le, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hba).mpr
    nlinarith
  · apply (div_le_iff₀ hba).mpr
    nlinarith
  · apply (div_le_iff₀ hba).mpr
    nlinarith [sq_nonneg (z - (a + b) / 2)]

include ha

theorem densityMargin_zero_ne :
    densityMargin a b 0 ≠ 0 := by
  unfold densityMargin
  exact div_ne_zero (mul_ne_zero (by simpa using ha.ne') (by linarith))
    (sub_pos.mpr hab).ne'

end

section
variable {ι : Type*} (a b : ℝ) (ha : 0 < a) (hab : a < b) (m k r : ℕ) (hr : 1 ≤ r) (z : ℝ)
  (hz : z ∈ Icc a b) (ε : Fin r → ℝ) (hε : ∀ l, |ε l| ≤ 1) (p : ι → ℝ) (B : ι → Fin r → ℝ)
  (i : ι) (hp : p i ∈ Icc a b) (hB : ∀ l, |B i l| ≤ 1)

def densityMarginPolynomial : ℝ[X] :=
  (X - C a) * (C b - X) * C ((b - a)⁻¹)

@[simp] theorem densityMarginPolynomial_eval :
    (densityMarginPolynomial a b).eval z = densityMargin a b z := by
  simp [densityMarginPolynomial, densityMargin, div_eq_mul_inv]

def densityCountPolynomial : ℝ[X] :=
  X ^ (k - r) * densityMarginPolynomial a b ^ r

@[simp] theorem densityCountPolynomial_eval (k r : ℕ) :
    (densityCountPolynomial a b k r).eval z = z ^ (k - r) * densityMargin a b z ^ r := by
  simp [densityCountPolynomial]

theorem densityCountPolynomial_natDegree (hrk : r ≤ k) :
    (densityCountPolynomial a b k r).natDegree ≤ k + r := by
  apply (natDegree_mul_le).trans
  have hp := (natDegree_pow_le (p := densityMarginPolynomial a b) (n := r)).trans
    (Nat.mul_le_mul_left r (by
        apply (natDegree_mul_le).trans
        have h₁ : (X - C a : ℝ[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (by simp)
        have h₂ : (C b - X : ℝ[X]).natDegree ≤ 1 :=
          (natDegree_sub_le _ _).trans (by simp)
        simpa using (natDegree_mul_le (p := X - C a) (q := C b - X)).trans (add_le_add h₁ h₂)))
  simp only [natDegree_X_pow]
  omega

/-- The actual exterior count factor, including counts above the cutoff. -/
def densityCountCoefficient (k : ℕ) : ℝ :=
  (∑ j : Fin (m + r + 1), exteriorWeight a b j *
    (exteriorNode a b (m + r) j ^ (k - r) *
      densityMargin a b (exteriorNode a b (m + r) j) ^ r)) / densityMargin a b 0 ^ r

include ha hab

variable {r}

/-- Exact target-count selection is derived from the concrete exterior
rule: every other count through m is annihilated. -/
theorem densityCountCoefficient_exact {k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hkm : k ≤ m) :
    densityCountCoefficient a b m r k = if k = r then 1 else 0 := by
  have he := exterior_rule_exact a b hab (m + r) (by omega)
      (degree_le_natDegree.trans (by
        exact_mod_cast (densityCountPolynomial_natDegree a b k r hrk).trans (Nat.add_le_add_right hkm r)))
  simp only [densityCountPolynomial_eval] at he
  unfold densityCountCoefficient
  rw [he]
  by_cases hkr : k = r
  · subst k
    simp [pow_ne_zero r (densityMargin_zero_ne ha hab)]
  · have hpos : k - r ≠ 0 := by omega
    simp [*]

/-- The incoming density is reset exactly as in (LB-loc-update). -/
def localDensityReset : ℝ :=
  z + densityMargin a b z / ((r : ℝ) * b) * p i * ∑ l, ε l * B i l

include hr hz hε hB

variable (r) {z ε}

theorem localDensityReset_slope_bound :
    |densityMargin a b z / ((r : ℝ) * b) * ∑ l, ε l * B i l| ≤
      (b - a) / (4 * b) := by
  have hb := ha.trans hab
  have hrR : 0 < (r : ℝ) := by positivity
  have hθ := densityMargin_bounds hab z hz
  have hsum : |∑ l, ε l * B i l| ≤ (r : ℝ) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _l : Fin r, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        bound
      _ = _ := by simp
  have hcoef :=
    div_nonneg hθ.1 (mul_pos hrR hb).le
  rw [abs_mul, abs_of_nonneg hcoef]
  refine le_trans (mul_le_mul_of_nonneg_left hsum hcoef) <| Eq.trans_le ?_ <| LE.le.trans_eq
    (div_le_div_of_nonneg_right hθ.2.2.2 hb.le) ?_
  · field_simp
  · ring

include hp

theorem localDensityReset_mem_interval :
    localDensityReset a b z ε p B i ∈ Icc a b := by
  have hb := ha.trans hab
  have hrR : 0 < (r : ℝ) := by positivity
  have hθ := densityMargin_bounds hab z hz
  have hp0 := ha.le.trans hp.1
  have hsum : |∑ l, ε l * B i l| ≤ (r : ℝ) := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _l : Fin r, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        bound
      _ = _ := by simp
  have hcoef :=
    div_nonneg hθ.1 (mul_pos hrR hb).le
  have hshift : |densityMargin a b z / ((r : ℝ) * b) * p i * ∑ l, ε l * B i l| ≤
      densityMargin a b z := by
    rw [abs_mul, abs_mul, abs_of_nonneg hcoef, abs_of_nonneg hp0]
    refine le_trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hcoef hp0)) <| Eq.trans_le ?_ <| LE.le.trans_eq
      (mul_le_mul_of_nonneg_left hp.2 (div_nonneg hθ.1 hb.le)) (div_mul_cancel₀ _ hb.ne')
    field_simp
  obtain ⟨hl, hu⟩ := abs_le.mp hshift
  constructor <;> dsimp [localDensityReset] <;> linarith [hθ.2.1, hθ.2.2.1]

/-- Symmetrization is the square-free coefficient divided by r!: it is
independent of any ordering chosen for the observation subset. -/
def densitySeparatedSym [DecidableEq ι] {r : ℕ}
    (B : ι → Fin r → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, densityModulationPolynomial B i).coeff (densityUnitExponent r) /
    (r.factorial : ℝ)

def densityPacketPrefactor : ℝ :=
  (r : ℝ) ^ r / (r.factorial : ℝ) * (b / densityMargin a b 0) ^ r

variable {r}

/-- The exact finite action of Gamma_{r,m}. -/
def densityPacketAction (D : ℕ) (f : ℝ → (Fin r → ℝ) → ℝ) : ℝ :=
  densityPacketPrefactor a b r * ∑ j : Fin (m + r + 1),
    exteriorWeight a b j *
      densityDerivativeAction D (f (exteriorNode a b (m + r) j))

end

variable {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ℝ) (ha : 0 < a) (hab : a < b)
  {m r : ℕ} (f : Fin r → Fin r) (D : ℕ)
  (j : Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1))) (hr : 1 ≤ r) (hD : 1 ≤ D)
  (hSD : S.card ≤ D) (hSm : S.card ≤ m) (hSr : S.card < r) (p : ι → ℝ) {B : ι → Fin r → ℝ}
include ha hab hr hD hSD in
theorem density_packet_product_exact :
    densityPacketAction a b m D (fun z ε => ∏ i ∈ S, localDensityReset a b z ε p B i) =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) * densitySeparatedSym B U := by
  have hb := (ha.trans hab).ne'
  unfold densityPacketAction localDensityReset
  simp_rw [density_derivative_product_exact S hD hSD]
  unfold densityCountCoefficient densitySeparatedSym
  have hsum : (∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
      ((∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r) /
        (r.factorial : ℝ))) =
      (∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
        (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r)) /
        (r.factorial : ℝ) := by simp_rw [← mul_div_assoc]; rw [Finset.sum_div]
  rw [hsum]
  unfold densityPacketPrefactor
  simp only [div_pow, mul_pow]
  rw [Finset.mul_sum]
  calc
    _ = ∑ j : Fin (m + r + 1),
      (exteriorWeight a b j *
        (exteriorNode a b (m + r) j ^ (S.card - r) *
          densityMargin a b (exteriorNode a b (m + r) j) ^ r) / densityMargin a b 0 ^ r) *
        ((∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          (∏ i ∈ U, densityModulationPolynomial B i).coeff (densityUnitExponent r)) /
          (r.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    _ = _ := by simp only [← Finset.sum_mul, Finset.sum_div]

private def densityAssignmentExponent : Fin r →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

private theorem densityAssignmentExponent_eq_unit_iff :
    densityAssignmentExponent f = densityUnitExponent r ↔ Function.Bijective f := by
  classical
  constructor
  · intro he
    have hs : Function.Surjective f := by
      intro l
      by_contra hn
      have hne (i : Fin r) : f i ≠ l := fun h => hn ⟨i, h⟩
      have hv := congrArg (fun d : Fin r →₀ ℕ => d l) he
      simp [densityAssignmentExponent, hne] at hv
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro hf
    let e := Equiv.ofBijective f hf
    change (∑ i, Finsupp.single (e i) 1) = densityUnitExponent r
    rw [e.sum_comp (fun l => Finsupp.single l 1)]
    ext l
    simp

/-- The selected coefficient is the genuine permanent, hence the sum of
all r! assignments of distinct marks to distinct observations. -/
theorem density_linear_product_permanent (B : Fin r → Fin r → ℝ) :
    (∏ i, densityModulationPolynomial B i).coeff (densityUnitExponent r) =
      ∑ σ : Equiv.Perm (Fin r), ∏ i, B i (σ i) := by
  classical
  unfold densityModulationPolynomial
  rw [Fintype.prod_sum]
  simp_rw [MvPolynomial.C_mul_X_eq_monomial]
  have hm (f : Fin r → Fin r) :
      (∏ i, MvPolynomial.monomial (Finsupp.single (f i) 1) (B i (f i))) =
      MvPolynomial.monomial (densityAssignmentExponent f) (∏ i, B i (f i)) :=
    (MvPolynomial.monomial_sum_prod Finset.univ _ _).symm
  simp_rw [hm]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  simp only [densityAssignmentExponent_eq_unit_iff]
  have hs : (∑ f : Fin r → Fin r, if Function.Bijective f then ∏ i, B i (f i) else 0) =
      ∑ f : {f : Fin r → Fin r // Function.Bijective f}, ∏ i, B i (f.1 i) := by
    apply Finset.sum_congr_set {f : Fin r → Fin r | Function.Bijective f}
    · intro f hf
      change Function.Bijective f at hf
      exact if_pos hf
    · intro f hf
      change ¬Function.Bijective f at hf
      exact if_neg hf
  rw [hs]
  apply Fintype.sum_equiv Equiv.bijectiveEquiv
  simp

/-- Coefficient-based symmetrization agrees with the paper's average over
permutations, for every enumeration of a cardinality-r subset. -/
theorem densitySeparatedSym_eq_permutation_average
    {S : Finset ι} (e : Fin r ≃ S) :
    densitySeparatedSym B S =
      (∑ σ : Equiv.Perm (Fin r), ∏ i, B (e i) (σ i)) / (r.factorial : ℝ) := by
  unfold densitySeparatedSym
  have he : (∏ i ∈ S, densityModulationPolynomial B i) =
      ∏ i : Fin r, densityModulationPolynomial (fun i l => B (e i) l) i := by
    rw [← Finset.prod_coe_sort]
    exact (e.prod_comp (fun i : S => densityModulationPolynomial B i)).symm
  rw [he, density_linear_product_permanent]

include ha hab hr hD hSD hSr

variable (r)

theorem density_packet_product_zero_of_small_count :
    densityPacketAction a b m D (fun z ε => ∏ i ∈ S, localDensityReset a b z ε p B i) = 0 := by
  rw [density_packet_product_exact S a b ha hab D hr hD hSD p,
    Finset.powersetCard_eq_empty.mpr hSr]
  simp

omit hSr
include hSm

/-- The full count selector identity for all counts through m. -/
theorem density_packet_product_count_selector :
    densityPacketAction a b m D (fun z ε => ∏ i ∈ S, localDensityReset a b z ε p B i) =
      if S.card = r then ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) * densitySeparatedSym B U else 0 := by
  by_cases hSr : r ≤ S.card
  · rw [density_packet_product_exact S a b ha hab D hr hD hSD p,
      densityCountCoefficient_exact a b ha hab m hr hSr hSm]
    simp
  · rw [density_packet_product_zero_of_small_count S a b ha hab r D hr hD hSD (by omega) p,
      if_neg (by omega)]

variable (m)

def densityPacketAtom : ℝ × (Fin r → ℝ) :=
  (exteriorNode a b (m + r) j.1, fun l => lobattoNode (derivativeOrder D) (j.2 l))

def densityPacketWeight : ℝ :=
  densityPacketPrefactor a b r * exteriorWeight a b j.1 *
    ∏ l, densityDerivativeWeight (j.2 l)

/-- Gamma_{r,m} as an actual finite signed measure on density marks. -/
def densityPacketSignedRule : SignedMeasure (ℝ × (Fin r → ℝ)) :=
  atomicSignedRule (densityPacketAtom a b m r D) (densityPacketWeight a b m r D)

omit ha hab hr hD hSD hSm

theorem densityPacketAtom_mem (hab : a ≤ b) (m r D : ℕ)
    (j : Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1))) :
    (densityPacketAtom a b m r D j).1 ∈ Icc a b ∧
      ∀ l, |(densityPacketAtom a b m r D j).2 l| ≤ 1 := by
  constructor
  · exact exteriorNode_mem a b hab
  · intro l
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem densityDerivativeWeight_variation :
    (∑ j : Fin (derivativeOrder D + 1), |densityDerivativeWeight j|) = (derivativeOrder D : ℝ) :=
  lobatto_derivative_rule_variation

theorem densityDerivativeWeight_tensor_variation :
    (∑ h : Fin r → Fin (derivativeOrder D + 1), ∏ l, |densityDerivativeWeight (h l)|) =
      (derivativeOrder D : ℝ) ^ r := by
  rw [← Fintype.prod_sum (fun (_l : Fin r) (j : Fin (derivativeOrder D + 1)) =>
    |densityDerivativeWeight j|)]
  simp only [densityDerivativeWeight_variation, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include ha hab hr

theorem densityPacketWeight_variation :
    (∑ j : Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1)),
      |densityPacketWeight a b m r D j|) =
      |densityPacketPrefactor a b r| *
        Real.cosh ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * (derivativeOrder D : ℝ) ^ r := by
  simp only [densityPacketWeight, abs_mul, Finset.abs_prod, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, densityDerivativeWeight_tensor_variation]
  rw [← Finset.sum_mul, ← Finset.mul_sum, exterior_rule_variation ha hab (by omega)]

include hD

theorem densityPacketSignedRule_totalVariation_bound :
    ((densityPacketSignedRule a b m r D).variation univ).toReal ≤
      |densityPacketPrefactor a b r| *
        Real.cosh ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * (D : ℝ) ^ r := by
  apply (atomicSignedRule_totalVariation_le _ _).trans
  rw [densityPacketWeight_variation a b ha hab m r D hr]
  have derivative_rule_variation :
      (∑ i : Fin (derivativeOrder D + 1), |lobattoDerivativeWeight i|) =
        derivativeOrder D ∧ (derivativeOrder D : ℝ) ≤ D := by
    constructor
    · exact lobatto_derivative_rule_variation
    · exact_mod_cast (derivativeOrder_bounds D hD).1
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) derivative_rule_variation.2 r)
    (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)

omit ha hab hr hD in
/-- The factorial normalization has the required exponential cost. -/
theorem densityPacketPrefactor_abs_le :
    |densityPacketPrefactor a b r| ≤ Real.exp (r : ℝ) * |b / densityMargin a b 0| ^ r := by
  unfold densityPacketPrefactor
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ r / (r.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r)
    (by positivity)

omit ha hab hr hD

end NearlyMinimax
