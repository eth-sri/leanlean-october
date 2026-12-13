module

public import Mathlib

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000

section
/-!
Algebraic and analytic ingredients of Section 4.
The declarations explicitly document which paper claims they cover.
-/

open Complex
namespace RoughRegime.Upper

/-- The complete cosine generating series, with its constant term corrected to one. -/
def cosineKernel (q : ℂ) (t : ℝ) : ℂ :=
  2 * (∑' k : ℕ, q ^ k * (Real.cos ((k : ℝ) * t) : ℂ)) - 1

theorem cosine_geometric_hasSum {q : ℂ} (t : ℝ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ k * (Real.cos ((k : ℝ) * t) : ℂ))
      (((1 - q * Complex.exp ((t : ℂ) * I))⁻¹ +
        (1 - q * Complex.exp ((-t : ℂ) * I))⁻¹) / 2) := by
  have ha : ‖q * Complex.exp ((t : ℂ) * I)‖ < 1 := by
    simp [*]
  have hb : ‖q * Complex.exp ((-t : ℂ) * I)‖ < 1 := by
    simpa only [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one] using hq
  convert ((hasSum_geometric_of_norm_lt_one ha).add
    (hasSum_geometric_of_norm_lt_one hb)).div_const 2 using 1
  ext k
  rw [Complex.ofReal_cos, Complex.cos, mul_pow, mul_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  ring

/-- Poisson-kernel identity underlying Lemma 4, for complex `q` in the open unit disk. -/
theorem cosineKernel_eq {q : ℂ} {t : ℝ} (hq : ‖q‖ < 1) :
    cosineKernel q t =
      (1 - q ^ 2) / (1 - 2 * q * (Real.cos t : ℂ) + q ^ 2) := by
  let E := Complex.exp ((t : ℂ) * I)
  let F := Complex.exp ((-t : ℂ) * I)
  have hEF : E * F = 1 := by
    dsimp [E, F]
    rw [← Complex.exp_add]
    have hz : (t : ℂ) * I + (-t : ℂ) * I = 0 := by push_cast; ring
    rw [hz, Complex.exp_zero]
  have hsum : E + F = 2 * (Real.cos t : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    dsimp [E, F]
    ring
  have hE : 1 - q * E ≠ 0 := by
    intro h
    have : q * E = 1 := by linear_combination -h
    have hnorm : ‖q * E‖ < 1 := by simpa [E, norm_mul] using hq
    simpa [this] using hnorm
  have hF : 1 - q * F ≠ 0 := by
    intro h
    have : q * F = 1 := by linear_combination -h
    have hnorm : ‖q * F‖ < 1 := by
      dsimp [F]
      simpa only [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one] using hq
    simpa [this] using hnorm
  rw [cosineKernel, (cosine_geometric_hasSum t hq).tsum_eq]
  grind

section
variable (lo hi : ℝ)

/-- The midpoint, half-width, geometric mean, and convergence ratio of the paper. -/
def intervalCenter : ℝ := (hi + lo) / 2
def intervalHalfWidth : ℝ := (hi - lo) / 2
def intervalGeometricMean : ℝ := Real.sqrt (lo * hi)
def intervalRho : ℝ :=
  (Real.sqrt hi - Real.sqrt lo) / (Real.sqrt hi + Real.sqrt lo)

end

theorem intervalRho_pos {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    0 < intervalRho lo hi := by
  unfold intervalRho
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hlo.le hlt))
    (add_pos (Real.sqrt_pos.mpr (lt_trans hlo hlt)) (Real.sqrt_pos.mpr hlo))

theorem intervalRho_lt_one {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    intervalRho lo hi < 1 := by
  unfold intervalRho
  have hu := Real.sqrt_pos.mpr hlo
  have hv := Real.sqrt_pos.mpr (lt_trans hlo hlt)
  bound

/-- The normalized reciprocal cosine series in Lemma 4, without any assumed series identity. -/
theorem interval_reciprocal_angular {lo hi t : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    cosineKernel (-(intervalRho lo hi : ℂ)) t =
      (intervalGeometricMean lo hi : ℂ) /
        (intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t : ℝ) := by
  let ρ := intervalRho lo hi
  have hρ := intervalRho_pos hlo hlt
  have hρ1 := intervalRho_lt_one hlo hlt
  have hn :
      (1 - intervalRho lo hi ^ 2) * intervalCenter lo hi =
        intervalGeometricMean lo hi * (1 + intervalRho lo hi ^ 2) ∧
      (1 - intervalRho lo hi ^ 2) * intervalHalfWidth lo hi =
        2 * intervalRho lo hi * intervalGeometricMean lo hi := by
    have hu := Real.sqrt_pos.mpr hlo
    have hv := Real.sqrt_pos.mpr (lt_trans hlo hlt)
    unfold intervalRho intervalCenter intervalHalfWidth intervalGeometricMean
    rw [Real.sqrt_mul hlo.le]
    grind
  have hC := hn.1
  have hD := hn.2
  have hpositive : 0 < intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t := by
    have hc := Real.neg_one_le_cos t
    have hd : 0 < intervalHalfWidth lo hi := by unfold intervalHalfWidth; positivity
    unfold intervalCenter intervalHalfWidth at *
    nlinarith
  have hnonzero := ne_of_gt hpositive
  have hgpositive : 0 < intervalGeometricMean lo hi := by
    unfold intervalGeometricMean
    exact Real.sqrt_pos.mpr (mul_pos hlo (lt_trans hlo hlt))
  have hden :
      (1 - 2 * (-(ρ : ℂ)) * (Real.cos t : ℂ) + (-(ρ : ℂ)) ^ 2) *
      (intervalGeometricMean lo hi : ℂ) =
      (1 - (-(ρ : ℂ)) ^ 2) *
      (intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t : ℝ) := by
    exact_mod_cast by
      dsimp [ρ]
      linear_combination -hC - Real.cos t * hD
  rw [cosineKernel_eq (by simpa [ρ, norm_neg, Complex.norm_real, abs_of_pos hρ] using hρ1)]
  have hdnonzero : (1 - 2 * (-(ρ : ℂ)) * (Real.cos t : ℂ) + (-(ρ : ℂ)) ^ 2) ≠ 0 := by
    have hB : (1 - (-(ρ : ℂ)) ^ 2) ≠ 0 := by
      simpa only [neg_sq] using (show (1 - (ρ : ℂ) ^ 2) ≠ 0 by exact_mod_cast by nlinarith)
    intro hz
    rw [hz, zero_mul] at hden
    exact mul_ne_zero hB (by exact_mod_cast hnonzero) hden.symm
  apply (div_eq_div_iff hdnonzero (by exact_mod_cast hnonzero)).mpr
  grind

open MeasureTheory ProbabilityTheory

/-- Ordered, distinct-sample lift of one monomial. The denominator is exactly `(n)_q`. -/
def monomialLift {Ω : Type*} {n q p : ℕ} (σ : Fin q → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  (n.descFactorial q : ℝ)⁻¹ *
    ∑ e : Fin q ↪ Fin n, ∏ i : Fin q, X (e i) ω (σ i)

/-- The Chebyshev series of Lemma 4; index `k + 1` enumerates the positive integers. -/
def reciprocalSeries (lo hi : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  1 + 2 * ∑' k : ℕ,
    (-(intervalRho lo hi : ℂ) * z) ^ (k + 1) *
      (((Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval
        ((x - intervalCenter lo hi) / intervalHalfWidth lo hi) : ℝ) : ℂ)

theorem reciprocalSeries_eq_cosineKernel {lo hi x : ℝ} {z : ℂ} {t : ℝ}
    (hrep : (x - intervalCenter lo hi) / intervalHalfWidth lo hi = Real.cos t)
    (hq : ‖(-(intervalRho lo hi : ℂ) * z)‖ < 1) :
    reciprocalSeries lo hi z x = cosineKernel (-(intervalRho lo hi : ℂ) * z) t := by
  let q := -(intervalRho lo hi : ℂ) * z
  have heval (k : ℕ) :
      (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval (Real.cos t) =
        Real.cos (((k + 1 : ℕ) : ℝ) * t) := by
    simpa using Polynomial.Chebyshev.T_real_cos t (k + 1 : ℕ)
  unfold reciprocalSeries cosineKernel
  rw [hrep]
  simp_rw [heval]
  rw [(cosine_geometric_hasSum t hq).summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one]
  ring

theorem interval_argument_mem {lo hi x : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hx : x ∈ Set.Icc lo hi) :
    (x - intervalCenter lo hi) / intervalHalfWidth lo hi ∈ Set.Icc (-1) 1 := by
  have hd : 0 < intervalHalfWidth lo hi := by unfold intervalHalfWidth; positivity
  constructor
  · apply (le_div_iff₀ hd).mpr
    unfold intervalCenter intervalHalfWidth
    grind
  · apply (div_le_iff₀ hd).mpr
    unfold intervalCenter intervalHalfWidth
    grind

/-- The `z = 1` reciprocal identity of Lemma 4, for every point in the interval. -/
theorem reciprocal_expansion_at_one {lo hi x : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hx : x ∈ Set.Icc lo hi) :
    reciprocalSeries lo hi 1 x = (intervalGeometricMean lo hi : ℂ) / (x : ℂ) := by
  let y := (x - intervalCenter lo hi) / intervalHalfWidth lo hi
  let t := Real.arccos y
  have hy := interval_argument_mem hlo hlt hx
  have hcos : Real.cos t = y := Real.cos_arccos hy.1 hy.2
  have hp := intervalRho_pos hlo hlt
  have hlt1 := intervalRho_lt_one hlo hlt
  rw [reciprocalSeries_eq_cosineKernel hcos.symm (by
      simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] using hlt1)]
  simp only [mul_one]
  rw [interval_reciprocal_angular hlo hlt]
  congr 1
  congr 1
  rw [hcos]
  dsimp [y]
  have hd : intervalHalfWidth lo hi ≠ 0 := by unfold intervalHalfWidth; positivity
  field_simp
  ring

/-- Slots of an exponent vector: variable `i` occurs `α i` times. -/
def ExponentSlots {p : ℕ} (α : Fin p →₀ ℕ) := Σ i : Fin p, Fin (α i)

instance {p : ℕ} (α : Fin p →₀ ℕ) : Fintype (ExponentSlots α) := by
  unfold ExponentSlots
  infer_instance

/-- A fixed ordering of the factors of a monomial. -/
def exponentCoordinates {p : ℕ} (α : Fin p →₀ ℕ) :
    Fin (Fintype.card (ExponentSlots α)) → Fin p :=
  fun j => ((Fintype.equivFin (ExponentSlots α)).symm j).1

theorem exponentSlots_card {p : ℕ} (α : Fin p →₀ ℕ) :
    Fintype.card (ExponentSlots α) = α.sum (fun _ e => e) := by
  unfold ExponentSlots
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm

theorem exponentCoordinates_prod {p : ℕ} (α : Fin p →₀ ℕ) (m : Fin p → ℝ) :
    (∏ j, m (exponentCoordinates α j)) = ∏ i : Fin p, m i ^ α i := by
  change (∏ j : Fin (Fintype.card (ExponentSlots α)),
    m (((Fintype.equivFin (ExponentSlots α)).symm j).1)) = _
  rw [Fintype.prod_equiv (Fintype.equivFin (ExponentSlots α)).symm
    (fun j => m (((Fintype.equivFin (ExponentSlots α)).symm j).1))
    (fun s : ExponentSlots α => m s.1) (fun _ => rfl)]
  unfold ExponentSlots
  rw [Fintype.prod_sigma]
  simp

/-- The polynomial lift, explicitly replacing each monomial by its distinct-sample statistic. -/
def polynomialLift {Ω : Type*} {n p : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  ∑ α ∈ F.support, F.coeff α * monomialLift (exponentCoordinates α) X ω

theorem chebyshev_abs_le_one {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) {k : ℕ} :
    |(Polynomial.Chebyshev.T ℝ (k : ℕ)).eval y| ≤ 1 := by
  rw [← Real.cos_arccos hy.1 hy.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

end RoughRegime.Upper
end

section
/-!
Centered-kernel orthogonality and covariance ingredients for Lemma 7.
No covariance identity or centering contraction is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace RoughRegime.UpperCovariance

variable {Ω : Type*} {n p r : ℕ}
  (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
  (X : Fin n → Ω → Fin p → ℝ) (ω : Ω)

def kernelSum : ℝ :=
  ∑ e : Fin r ↪ Fin n, H (fun i => X (e i) ω)

/-- The normalization in the centered expansion of the manuscript's lift. -/
def kernelStatistic : ℝ :=
  ((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * kernelSum H X ω

/-- Finite centered expansion, with the exact coefficients from the paper's Taylor lift. -/
def centeredKernelExpansion {R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  c + ∑ r : Fin R, kernelStatistic (H r) X ω

/-- The centered derivative expression appearing in the proof of Lemma 7. -/
def centeredDerivativeLift (R : ℕ)
    (F : MvPolynomial (Fin p) ℝ) (m : Fin p → ℝ)
    (Y : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  centeredKernelExpansion (MvPolynomial.eval m F)
    (fun r : Fin R => iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m) Y

end RoughRegime.UpperCovariance
end

section
/-! Exact Fréchet derivatives of monomials, including orders above the degree. -/

namespace RoughRegime.PolynomialDerivatives

section
variable {p q r : ℕ} {c : ℝ} (σ : Fin q → Fin p) (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ)
  (x : Fin p → ℝ)

def monomial : ℝ := ∏ i, x (σ i)

def slotMap : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (σ i))

@[simp] theorem slotMap_apply (i : Fin q) :
    slotMap σ x i = x (σ i) := rfl

theorem monomial_iteratedFDeriv :
    iteratedFDeriv ℝ r (monomial σ) m v =
      ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
        if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) := by
  classical
  let H := ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin q) ℝ
  have he : monomial σ = H ∘ slotMap σ := by
    funext x
    simp [monomial, H]
  rw [he, (slotMap σ).iteratedFDeriv_comp_right H.contDiff m (show (r : WithTop ℕ∞) ≤ ⊤ from le_top),
    H.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply, H,
    ContinuousMultilinearMap.mkPiAlgebra_apply, slotMap_apply, Pi.compRightL_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    simp
  rfl

@[fun_prop] theorem monomial_contDiff :
    ContDiff ℝ ⊤ (monomial σ) := by
  unfold monomial
  fun_prop

theorem monomial_iteratedFDeriv_above_degree
    (hr : q < r) :
    iteratedFDeriv ℝ r (monomial σ) m v = 0 := by
  classical
  rw [monomial_iteratedFDeriv]
  simp [*]

theorem monomial_derivative_const_mul :
    iteratedFDeriv ℝ r (fun x => c * monomial σ x) m v =
      c * iteratedFDeriv ℝ r (monomial σ) m v := by
  change (iteratedFDeriv ℝ r (c • monomial σ) m) v =
    (c • iteratedFDeriv ℝ r (monomial σ) m) v
  rw [iteratedFDeriv_const_smul_apply
    ((monomial_contDiff σ).contDiffAt.of_le (show (r : WithTop ℕ∞) ≤ ⊤ from le_top))]

end

variable {p r : ℕ} {F : MvPolynomial (Fin p) ℝ}

theorem polynomial_eq_monomials :
    (fun x => MvPolynomial.eval x F) =
      fun x => ∑ α ∈ F.support, F.coeff α * monomial (Upper.exponentCoordinates α) x := by
  funext x
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro α _
  rw [monomial, Upper.exponentCoordinates_prod]

@[fun_prop] theorem polynomial_contDiff :
    ContDiff ℝ ⊤ (fun x => MvPolynomial.eval x F) := by
  rw [polynomial_eq_monomials]
  fun_prop

theorem polynomial_iteratedFDeriv_monomial_sum
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v =
      ∑ α ∈ F.support, F.coeff α *
        iteratedFDeriv ℝ r (monomial (Upper.exponentCoordinates α)) m v := by
  rw [polynomial_eq_monomials, iteratedFDeriv_fun_sum_apply]
  · simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro α _
    exact monomial_derivative_const_mul _ _ _
  · intro α _
    exact (contDiff_const.mul (monomial_contDiff (Upper.exponentCoordinates α))).contDiffAt.of_le
      (show (r : WithTop ℕ∞) ≤ ⊤ from le_top)

end RoughRegime.PolynomialDerivatives
end

section
open MeasureTheory ProbabilityTheory

namespace RoughRegime.LiftTranslation

/-- Marginalizing an ordered injective tuple over unused slots gives the exact
remaining falling-factorial multiplicity. -/
theorem sum_embedding_restriction {A B : Type*} [Fintype A] [Fintype B]
    {n : ℕ} {f : (A ↪ Fin n) → ℝ} :
    (∑ e : A ⊕ B ↪ Fin n, f (Function.Embedding.inl.trans e)) =
      ((n - Fintype.card A).descFactorial (Fintype.card B) : ℝ) *
        ∑ e : A ↪ Fin n, f e := by
  classical
  let E := Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α := A) (β := B) (γ := Fin n)
  refine Eq.trans ?_ <| Eq.trans (E.sum_comp (fun u : Σ e : A ↪ Fin n, B ↪ ↥(Set.range e)ᶜ =>
    f u.1)) <| Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  · rfl
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq]
    have hcard : Fintype.card ↥(Set.range e)ᶜ = n - Fintype.card A := by
      change Fintype.card {j : Fin n // ¬j ∈ Set.range e} = _
      rw [Fintype.card_subtype_compl]
      rw [← Fintype.card_congr e.toEquivRange, Fintype.card_fin]
    rw [hcard]

/-- Normalization cancels precisely the multiplicity of unused sample slots. -/
theorem normalized_embedding_subtype_restriction {A : Type*} [Fintype A]
    {n : ℕ} (hn : Fintype.card A ≤ n) {S : Finset A} (f : (↥S ↪ Fin n) → ℝ) :
    (n.descFactorial (Fintype.card A) : ℝ)⁻¹ *
        (∑ e : A ↪ Fin n, f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e)) =
      (n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, f e := by
  classical
  have sum_embedding_subtype_restriction :
      (∑ e : A ↪ Fin n, f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e)) =
        ((n - S.card).descFactorial (Fintype.card A - S.card) : ℝ) *
          ∑ e : ↥S ↪ Fin n, f e := by
    classical
    let C := (S : Set A)ᶜ
    let E :=
      Equiv.embeddingCongr (Equiv.Set.sumCompl (S : Set A)) (Equiv.refl (Fin n))
    calc
      _ = _ :=
        (E.sum_comp (fun e : A ↪ Fin n =>
          f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e))).symm
      _ = ∑ e : ↥S ⊕ C ↪ Fin n, f (Function.Embedding.inl.trans e) := by
        apply Finset.sum_congr rfl
        intro e _
        congr 1
        apply Function.Embedding.ext
        intro i
        change e ((Equiv.Set.sumCompl (S : Set A)).symm (i : A)) = e (Sum.inl i)
        rw [Equiv.Set.sumCompl_symm_apply_of_mem (show (i : A) ∈ (S : Set A) from i.property)]
        rfl
      _ = _ := sum_embedding_restriction
      _ = _ := by
        have hcard : Fintype.card C = Fintype.card A - S.card := by
          change Fintype.card {i : A // ¬i ∈ S} = _
          simp
        rw [hcard]
        simp
  rw [sum_embedding_subtype_restriction]
  have hq : (n.descFactorial (Fintype.card A) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hn))
  have hprod : ((n - S.card).descFactorial (Fintype.card A - S.card) : ℝ) *
      (n.descFactorial S.card : ℝ) = n.descFactorial (Fintype.card A) := by
    exact_mod_cast (Nat.descFactorial_mul_descFactorial S.card_le_univ)
  grind

theorem range_embedding_of_subset_equiv {A B : Type*} [Fintype A] [Fintype B]
    {S : Finset B} (a : A ≃ ↥S) :
    Set.range (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) = S := by
  simp

/-- An ordered injective tuple consists of its unordered range and an ordering of that range. -/
theorem sum_embeddings_by_range {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A ↪ B) → ℝ) :
    (∑ e : A ↪ B, f e) =
      ∑ S : Finset B, ∑ a : A ≃ ↥S,
        f (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) := by
  classical
  let g : (Σ S : Finset B, A ≃ ↥S) → (A ↪ B) :=
    fun u => u.2.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ u.1))
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨S, a⟩ ⟨T, b⟩ h
      have hST : S = T := by
        apply Finset.coe_injective
        rw [← range_embedding_of_subset_equiv a, ← range_embedding_of_subset_equiv b]
        grind
      subst T
      have hab : a = b := by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact congrArg (fun e : A ↪ B => e i) h
      subst b
      rfl
    · intro e
      let S := Finset.univ.map e
      have hS : Set.range e = (S : Set B) := by ext j; simp [S]
      let a := e.toEquivRange.trans (Set.equivOfEq hS)
      solve_by_elim
  trans ∑ u : Σ S : Finset B, A ≃ ↥S, f (g u)
  · exact ((Equiv.ofBijective g hg).sum_comp f).symm
  rw [Fintype.sum_sigma]

/-- Grouping the derivative injections by their range removes all dependence on
how the selected monomial slots are ordered. -/
theorem monomial_derivative_sample_sum {n p q r : ℕ} (σ : Fin q → Fin p)
    (m : Fin p → ℝ) (Y : Fin n → Fin p → ℝ) :
    (∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial σ) m (fun i => Y (e i))) =
      ∑ S : Finset (Fin q), (Fintype.card (Fin r ≃ ↥S) : ℝ) *
        ((∏ j ∈ Sᶜ, m (σ j)) * (∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i))) := by
  classical
  simp_rw [RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv]
  rw [Finset.sum_comm, sum_embeddings_by_range]
  apply Finset.sum_congr rfl
  intro S _
  have hsamp (a : Fin r ≃ ↥S) :
      (∑ e : Fin r ↪ Fin n,
        ∏ j : Fin q, if h : j ∈ Set.range
            (a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))) then
          Y (e ((a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))).toEquivRange.symm
            ⟨j, h⟩)) (σ j) else m (σ j)) =
        (∏ j ∈ Sᶜ, m (σ j)) * (∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i)) := by
    calc
      _ = ∑ e : Fin r ↪ Fin n, (∏ i : Fin r, Y (e i) (σ (a i))) * (∏ j ∈ Sᶜ, m (σ j)) := by
        apply Finset.sum_congr rfl
        intro e _
        classical
        let b := a.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ S))
        let f := fun j => if h : j ∈ Set.range b then (fun i => Y (e i)) (b.toEquivRange.symm ⟨j, h⟩) (σ j)
          else m (σ j)
        have hb := range_embedding_of_subset_equiv a
        change (∏ j : Fin q, f j) = _
        rw [← Finset.prod_mul_prod_compl S f]
        congr 1
        · apply Eq.trans (Finset.prod_coe_sort S f).symm
          apply Eq.trans (a.prod_comp (fun j : ↥S => f j)).symm
          apply Finset.prod_congr rfl
          intro i _
          have hi : (a i : Fin q) ∈ Set.range b := ⟨i, rfl⟩
          simp only [f, dite_eq_left hi]
          change (fun i => Y (e i)) (b.toEquivRange.symm ⟨b i, _⟩) (σ (a i)) = _
          simp
        · apply Finset.prod_congr rfl
          intro j hj
          apply dite_eq_right
          rw [hb]
          simpa using Finset.mem_compl.mp hj
      _ = _ := by
        rw [← Finset.sum_mul]
        let Y' := fun j i => Y j (σ i)
        have sum_samples_subset_equiv :
            (∑ e : Fin r ↪ Fin n, ∏ i : Fin r, Y' (e i) (a i)) =
              ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y' (e i) i := by
          classical
          let E :=
            Equiv.embeddingCongr a (Equiv.refl (Fin n))
          refine Eq.trans ?_ (E.sum_comp (fun e : ↥S ↪ Fin n => ∏ i : ↥S, Y' (e i) i))
          apply Finset.sum_congr rfl
          intro e _
          rw [← a.prod_comp]
          apply Finset.prod_congr rfl
          intro i _
          simp [E, Equiv.embeddingCongr, Function.Embedding.congr_apply]
        rw [sum_samples_subset_equiv]
        exact mul_comm _ _
  simp_rw [hsamp]
  simp

theorem card_equiv_fin_subset {q r : ℕ} (S : Finset (Fin q)) :
    Fintype.card (Fin r ≃ ↥S) = if S.card = r then r.factorial else 0 := by
  classical
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using h.symm))]
    simp
  · have hempty : IsEmpty (Fin r ≃ ↥S) := ⟨fun a => h (by simpa using (Fintype.card_congr a).symm)⟩
    exact Fintype.card_eq_zero

section
variable {Ω : Type*} {n p q : ℕ} {σ : Fin q → Fin p} (R : ℕ) (f : (Fin p → ℝ) → ℝ)
  (m : Fin p → ℝ) (Y : Fin n → Ω → Fin p → ℝ)

/-- The derivative-defined distinct-sample expression at any expansion point. -/
def derivativeLiftAt
    (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.range (R + 1),
    (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r f m (fun i => Y (e i) ω))

/-- A monomial lift agrees exactly with the centered derivative expansion at its degree. -/
theorem monomialLift_eq_derivativeLiftAt
    {m : Fin p → ℝ}
    (hqn : q ≤ n) {ω : Ω} :
    RoughRegime.Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
      derivativeLiftAt q (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω := by
  classical
  have monomialLift_centering :
      RoughRegime.Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
        ∑ S : Finset (Fin q), (∏ i ∈ Sᶜ, m (σ i)) *
          ((n.descFactorial S.card : ℝ)⁻¹ *
            ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) := by
    classical
    unfold RoughRegime.Upper.monomialLift
    simp only [Pi.add_apply]
    simp_rw [Fintype.prod_add (fun i => Y _ ω (σ i)) (fun i => m (σ i))]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    have hprod (e : Fin q ↪ Fin n) :
        (∏ i ∈ S, Y (e i) ω (σ i)) =
          ∏ i : ↥S, Y (e i) ω (σ i) := (Finset.prod_coe_sort S (fun i => Y (e i) ω (σ i))).symm
    simp_rw [hprod]
    rw [← Finset.sum_mul]
    have h : (n.descFactorial q : ℝ)⁻¹ * (∑ e : Fin q ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) =
        (n.descFactorial S.card : ℝ)⁻¹ * (∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) :=
      by
        simpa using (normalized_embedding_subtype_restriction (by simpa using hqn)
          (fun e : ↥S ↪ Fin n => ∏ i : ↥S, Y (e i) ω (σ i)))
    grind
  rw [monomialLift_centering]
  unfold derivativeLiftAt
  let Y' := fun j => Y j ω
  have hexp (r : ℕ) (hr : r ∈ Finset.range (q + 1)) :
      (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
        iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial σ) m (fun i => Y' (e i))) =
        ∑ S : Finset (Fin q), if S.card = r then
          (∏ j ∈ Sᶜ, m (σ j)) *
            ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y' (e i) (σ i))
          else 0 := by
    classical
    rw [monomial_derivative_sample_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [card_equiv_fin_subset]
    split_ifs with h
    · rw [h]
      field_simp
    · simp
  calc
    _ = ∑ r ∈ Finset.range (q + 1), ∑ S : Finset (Fin q),
        if S.card = r then (∏ j ∈ Sᶜ, m (σ j)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      have hS : S.card ∈ Finset.range (q + 1) := by
        apply Finset.mem_range.mpr
        have hcard := S.card_le_univ
        simp only [Fintype.card_fin] at hcard
        omega
      simp [hS]
    _ = _ := Finset.sum_congr rfl (fun r hr => (hexp r hr).symm)

end

theorem derivativeLiftAt_monomial_stable {Ω : Type*} {n p q R : ℕ}
    {σ : Fin q → Fin p} {Y : Fin n → Ω → Fin p → ℝ} {m : Fin p → ℝ}
    (hqR : q ≤ R) {ω : Ω} :
    derivativeLiftAt R (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω =
      derivativeLiftAt q (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω := by
  classical
  unfold derivativeLiftAt
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hqR 1))
  intro r _ hr
  have hzero (e : Fin r ↪ Fin n) :=
    RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv_above_degree σ m
      (fun i => Y (e i) ω) (by
          have hr' : ¬r < q + 1 := fun h => hr (Finset.mem_range.mpr h)
          omega)
  simp [*]

theorem derivativeLiftAt_polynomial_monomial_sum {Ω : Type*} {n p : ℕ}
    (R : ℕ) (F : MvPolynomial (Fin p) ℝ) (Y : Fin n → Ω → Fin p → ℝ)
    (m : Fin p → ℝ) (ω : Ω) :
    derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω =
      ∑ α ∈ F.support, F.coeff α * derivativeLiftAt R
        (RoughRegime.PolynomialDerivatives.monomial (RoughRegime.Upper.exponentCoordinates α)) m Y ω := by
  classical
  unfold derivativeLiftAt
  have hstep (r : ℕ) :
      (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
        iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m (fun i => Y (e i) ω)) =
      ∑ α ∈ F.support, F.coeff α *
        ((((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
          iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial
            (RoughRegime.Upper.exponentCoordinates α)) m (fun i => Y (e i) ω))) := by
    simp_rw [RoughRegime.PolynomialDerivatives.polynomial_iteratedFDeriv_monomial_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  exact (Finset.mul_sum _ _ _).symm

/-- Complete algebraic identity identifying the original coefficient lift with its
centered derivative expansion. The center is arbitrary; no population identity is assumed. -/
theorem polynomialLift_eq_centeredDerivativeLift {Ω : Type*} {n p R : ℕ}
    {F : MvPolynomial (Fin p) ℝ} {X : Fin n → Ω → Fin p → ℝ} {m : Fin p → ℝ}
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) :
    RoughRegime.Upper.polynomialLift F X =
      RoughRegime.UpperCovariance.centeredDerivativeLift R F m (fun j ω => X j ω - m) := by
  funext ω
  have hX : (fun j ω => (X j ω - m) + m) = X := by
    simp
  let Y := fun j => (fun ω => ((X j ω) - m))
  have derivativeLiftAt_eq_centeredDerivativeLift :
      derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω =
        RoughRegime.UpperCovariance.centeredDerivativeLift R F m Y ω := by
    classical
    unfold derivativeLiftAt RoughRegime.UpperCovariance.centeredDerivativeLift
      RoughRegime.UpperCovariance.centeredKernelExpansion
      RoughRegime.UpperCovariance.kernelStatistic RoughRegime.UpperCovariance.kernelSum
    rw [Finset.sum_range_succ']
    simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.descFactorial_zero, Nat.cast_one,
      one_mul, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin, Nat.cast_one, one_mul]
    rw [add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range
      (fun r => (((r + 1).factorial : ℝ) * (n.descFactorial (r + 1) : ℝ))⁻¹ *
        ∑ e : Fin (r + 1) ↪ Fin n,
          iteratedFDeriv ℝ (r + 1) (fun x => MvPolynomial.eval x F) m (fun i => Y (e i) ω)) R).symm
  rw [← derivativeLiftAt_eq_centeredDerivativeLift]
  let Y := fun j ω => X j ω - m
  have polynomialLift_eq_derivativeLiftAt :
      RoughRegime.Upper.polynomialLift F (fun j ω => Y j ω + m) ω =
        derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω := by
    classical
    rw [derivativeLiftAt_polynomial_monomial_sum]
    unfold RoughRegime.Upper.polynomialLift
    apply Finset.sum_congr rfl
    intro α hα
    congr 1
    have hqR : Fintype.card (RoughRegime.Upper.ExponentSlots α) ≤ R := by
      rw [RoughRegime.Upper.exponentSlots_card]
      exact (MvPolynomial.le_totalDegree hα).trans hdeg
    rw [derivativeLiftAt_monomial_stable hqR]
    exact monomialLift_eq_derivativeLiftAt Y (hqR.trans hRn)
  rw [← polynomialLift_eq_derivativeLiftAt, hX]

end RoughRegime.LiftTranslation
end
