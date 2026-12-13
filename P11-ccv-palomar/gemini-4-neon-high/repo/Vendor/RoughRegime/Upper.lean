module

public import Mathlib

@[expose] public section

noncomputable section
open scoped BigOperators
open Complex

namespace RoughRegime.Upper

def cosineKernel (q : ℂ) (t : ℝ) : ℂ :=
  2 * (∑' k : ℕ, q ^ k * (Real.cos ((k : ℝ) * t) : ℂ)) - 1

lemma cosine_geometric_hasSum (q : ℂ) (t : ℝ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ k * (Real.cos ((k : ℝ) * t) : ℂ))
      (((1 - q * Complex.exp ((t : ℂ) * I))⁻¹ +
        (1 - q * Complex.exp ((-t : ℂ) * I))⁻¹) / 2) := by
  have ha : ‖q * Complex.exp ((t : ℂ) * I)‖ < 1 := by simpa [norm_mul] using hq
  have hb : ‖q * Complex.exp ((-t : ℂ) * I)‖ < 1 := by
    simpa only [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one] using hq
  convert ((hasSum_geometric_of_norm_lt_one ha).add
    (hasSum_geometric_of_norm_lt_one hb)).div_const 2 using 1
  ext k
  rw [Complex.ofReal_cos, Complex.cos, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [show -(↑k * (t : ℂ)) * I = ↑k * ((-t : ℂ) * I) by ring,
    show ↑k * (t : ℂ) * I = ↑k * ((t : ℂ) * I) by ring]
  ring

theorem cosineKernel_eq (q : ℂ) (t : ℝ) (hq : ‖q‖ < 1) :
    cosineKernel q t = (1 - q ^ 2) / (1 - 2 * q * (Real.cos t : ℂ) + q ^ 2) := by
  let E : ℂ := Complex.exp ((t : ℂ) * I)
  let F : ℂ := Complex.exp ((-t : ℂ) * I)
  have hEF : E * F = 1 := by
    dsimp [E, F]; rw [← Complex.exp_add, show (t : ℂ) * I + (-t : ℂ) * I = 0 by ring, Complex.exp_zero]
  have hsum : E + F = 2 * (Real.cos t : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; dsimp [E, F]; ring
  have hE : 1 - q * E ≠ 0 := fun h => by
    have : q * E = 1 := by linear_combination -h
    have hnorm : ‖q * E‖ < 1 := by simpa [E, norm_mul] using hq
    simp [this] at hnorm
  have hF : 1 - q * F ≠ 0 := fun h => by
    have : q * F = 1 := by linear_combination -h
    have hnorm : ‖q * F‖ < 1 := by
      dsimp [F]; simpa only [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one] using hq
    simp [this] at hnorm
  rw [cosineKernel, (cosine_geometric_hasSum q t hq).tsum_eq]
  change 2 * (((1 - q * E)⁻¹ + (1 - q * F)⁻¹) / 2) - 1 = _
  rw [show 1 - 2 * q * (Real.cos t : ℂ) + q ^ 2 = (1 - q * E) * (1 - q * F) by
    linear_combination q * hsum - q ^ 2 * hEF]
  field_simp; linear_combination -q ^ 2 * hEF

def intervalCenter (lo hi : ℝ) : ℝ := (hi + lo) / 2
def intervalHalfWidth (lo hi : ℝ) : ℝ := (hi - lo) / 2
def intervalGeometricMean (lo hi : ℝ) : ℝ := Real.sqrt (lo * hi)
def intervalRho (lo hi : ℝ) : ℝ :=
  (Real.sqrt hi - Real.sqrt lo) / (Real.sqrt hi + Real.sqrt lo)

lemma intervalRho_pos (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) : 0 < intervalRho lo hi :=
  div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hlo.le hlt))
    (add_pos (Real.sqrt_pos.mpr (hlo.trans hlt)) (Real.sqrt_pos.mpr hlo))

lemma intervalRho_lt_one (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) : intervalRho lo hi < 1 := by
  have hu := Real.sqrt_pos.mpr hlo
  have hv := Real.sqrt_pos.mpr (hlo.trans hlt)
  exact (div_lt_one (add_pos hv hu)).mpr (by linarith)

lemma interval_argument_mem (lo hi x : ℝ) (_hlo : 0 < lo) (hlt : lo < hi)
    (hx : x ∈ Set.Icc lo hi) :
    (x - intervalCenter lo hi) / intervalHalfWidth lo hi ∈ Set.Icc (-1) 1 := by
  have hd : 0 < intervalHalfWidth lo hi := by unfold intervalHalfWidth; linarith
  rw [Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  unfold intervalCenter intervalHalfWidth; constructor <;> linarith [hx.1, hx.2]

lemma chebyshev_abs_le_one (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) (k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ (k : ℕ)).eval y| ≤ 1 := by
  rw [← Real.cos_arccos hy.1 hy.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

lemma reciprocal_real_series (lo hi x : ℝ) (hlo : 0 < lo) (hlt : lo < hi)
    (hx : x ∈ Set.Icc lo hi) :
    1 + 2 * ∑' k : ℕ, (-intervalRho lo hi) ^ (k + 1) *
      (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval
        ((x - intervalCenter lo hi) / intervalHalfWidth lo hi) =
      intervalGeometricMean lo hi / x := by
  let ρ := intervalRho lo hi
  let y := (x - intervalCenter lo hi) / intervalHalfWidth lo hi
  let t := Real.arccos y
  have hy := interval_argument_mem lo hi x hlo hlt hx
  have hcos : Real.cos t = y := Real.cos_arccos hy.1 hy.2
  have hρ := intervalRho_pos lo hi hlo hlt
  have hρ1 := intervalRho_lt_one lo hi hlo hlt
  have hq : ‖(-(ρ : ℂ))‖ < 1 := by simpa [ρ, norm_neg, Complex.norm_real, abs_of_pos hρ] using hρ1
  have hhi : 0 < hi := hlo.trans hlt
  have hnorm : (1 - ρ ^ 2) * intervalCenter lo hi = intervalGeometricMean lo hi * (1 + ρ ^ 2) ∧
      (1 - ρ ^ 2) * intervalHalfWidth lo hi = 2 * ρ * intervalGeometricMean lo hi := by
    have hs : Real.sqrt hi + Real.sqrt lo ≠ 0 := by positivity
    unfold ρ intervalRho intervalCenter intervalHalfWidth intervalGeometricMean
    rw [Real.sqrt_mul hlo.le]
    constructor <;> field_simp <;> nlinarith [Real.sq_sqrt hlo.le, Real.sq_sqrt hhi.le]
  have hxpos : 0 < x := hlo.trans_le hx.1
  have hxcos : intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t = x := by
    rw [hcos]; dsimp [y]; unfold intervalCenter intervalHalfWidth
    have : hi - lo ≠ 0 := by linarith
    field_simp; ring
  have hden : (1 - 2 * (-ρ) * Real.cos t + (-ρ) ^ 2) * intervalGeometricMean lo hi =
      (1 - (-ρ) ^ 2) * x := by
    rw [← hxcos]; linear_combination -hnorm.1 - Real.cos t * hnorm.2
  have hck : cosineKernel (-(ρ : ℂ)) t = (intervalGeometricMean lo hi : ℂ) / (x : ℂ) := by
    rw [cosineKernel_eq _ _ hq]
    have hdenC : (1 - 2 * (-(ρ : ℂ)) * (Real.cos t : ℂ) + (-(ρ : ℂ)) ^ 2) *
        (intervalGeometricMean lo hi : ℂ) = (1 - (-(ρ : ℂ)) ^ 2) * (x : ℂ) := by exact_mod_cast hden
    have h1ρ : (1 - (-(ρ : ℂ)) ^ 2) ≠ 0 := by
      rw [neg_sq]; exact_mod_cast (by nlinarith : (1 - ρ ^ 2 : ℝ) ≠ 0)
    have hdz : (1 - 2 * (-(ρ : ℂ)) * (Real.cos t : ℂ) + (-(ρ : ℂ)) ^ 2) ≠ 0 := fun hz => by
      rw [hz, zero_mul] at hdenC; exact mul_ne_zero h1ρ (by exact_mod_cast hxpos.ne') hdenC.symm
    rw [div_eq_div_iff hdz (by exact_mod_cast hxpos.ne')]; linear_combination -hdenC
  have hser : (1 : ℂ) + 2 * ∑' k : ℕ, (-(ρ : ℂ)) ^ (k + 1) *
      (((Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval y : ℝ) : ℂ) = cosineKernel (-(ρ : ℂ)) t := by
    have hs := (cosine_geometric_hasSum (-(ρ : ℂ)) t hq).summable
    unfold cosineKernel
    rw [← hcos, hs.tsum_eq_zero_add]
    simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, pow_zero, Nat.cast_zero, zero_mul,
      Real.cos_zero, Complex.ofReal_one, mul_one]
    ring
  rw [hck] at hser
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_tsum, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_div] using hser

def monomialLift {Ω : Type*} {n q p : ℕ} (σ : Fin q → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  (n.descFactorial q : ℝ)⁻¹ * ∑ e : Fin q ↪ Fin n, ∏ i : Fin q, X (e i) ω (σ i)

def ExponentSlots {p : ℕ} (α : Fin p →₀ ℕ) := Σ i : Fin p, Fin (α i)

instance {p : ℕ} (α : Fin p →₀ ℕ) : Fintype (ExponentSlots α) := by unfold ExponentSlots; infer_instance

def exponentCoordinates {p : ℕ} (α : Fin p →₀ ℕ) :
    Fin (Fintype.card (ExponentSlots α)) → Fin p :=
  fun j => ((Fintype.equivFin (ExponentSlots α)).symm j).1

lemma exponentSlots_card {p : ℕ} (α : Fin p →₀ ℕ) :
    Fintype.card (ExponentSlots α) = α.sum (fun _ e => e) := by
  unfold ExponentSlots; rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm

lemma exponentCoordinates_prod_gen {M : Type*} [CommMonoid M] {p : ℕ} (α : Fin p →₀ ℕ) (m : Fin p → M) :
    (∏ j, m (exponentCoordinates α j)) = ∏ i : Fin p, m i ^ α i := by
  change (∏ j : Fin (Fintype.card (ExponentSlots α)),
    m (((Fintype.equivFin (ExponentSlots α)).symm j).1)) = _
  rw [Fintype.prod_equiv (Fintype.equivFin (ExponentSlots α)).symm _ (fun s : ExponentSlots α => m s.1)
    (fun _ => rfl)]
  unfold ExponentSlots; rw [Fintype.prod_sigma]; simp

lemma exponentCoordinates_prod {p : ℕ} (α : Fin p →₀ ℕ) (m : Fin p → ℝ) :
    (∏ j, m (exponentCoordinates α j)) = ∏ i : Fin p, m i ^ α i :=
  exponentCoordinates_prod_gen α m

def polynomialLift {Ω : Type*} {n p : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) : ℝ :=
  ∑ α ∈ F.support, F.coeff α * monomialLift (exponentCoordinates α) X ω

end RoughRegime.Upper

namespace RoughRegime.PolynomialDerivatives

def monomialGen {𝕜 : Type*} [CommMonoid 𝕜] {p q : ℕ} (σ : Fin q → Fin p) (x : Fin p → 𝕜) : 𝕜 :=
  ∏ i, x (σ i)

def monomial {p q : ℕ} (σ : Fin q → Fin p) (x : Fin p → ℝ) : ℝ := monomialGen σ x

theorem monomialGen_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p q r : ℕ}
    (σ : Fin q → Fin p) (m : Fin p → 𝕜) (v : Fin r → Fin p → 𝕜) :
    iteratedFDeriv 𝕜 r (monomialGen σ) m v =
      ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
        if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) := by
  classical
  let H := ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin q) 𝕜
  let S : (Fin p → 𝕜) →L[𝕜] (Fin q → 𝕜) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
  have he : monomialGen (𝕜 := 𝕜) σ = H ∘ S := funext fun x => by simp [monomialGen, H, S]
  rw [he, S.iteratedFDeriv_comp_right H.contDiff m (le_top : (r : WithTop ℕ∞) ≤ ⊤), H.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply, H, S,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Pi.compRightL_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · rcases h with ⟨k, rfl⟩; simp
  · rfl

theorem monomial_iteratedFDeriv {p q r : ℕ} (σ : Fin q → Fin p)
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℝ r (monomial σ) m v =
      ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
        if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) :=
  monomialGen_iteratedFDeriv σ m v

@[fun_prop] theorem monomialGen_contDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p q : ℕ}
    (σ : Fin q → Fin p) : ContDiff 𝕜 ⊤ (monomialGen (𝕜 := 𝕜) σ) := by
  unfold monomialGen; fun_prop

theorem monomial_iteratedFDeriv_above_degree {p q r : ℕ} (σ : Fin q → Fin p)
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) (hr : q < r) :
    iteratedFDeriv ℝ r (monomial σ) m v = 0 := by
  classical
  have : IsEmpty (Fin r ↪ Fin q) := ⟨fun a => by
    have := Fintype.card_le_of_injective a a.injective; simp at this; omega⟩
  rw [monomial_iteratedFDeriv]; exact Finset.sum_eq_zero fun a _ => isEmptyElim a

theorem polynomial_eq_monomials {p : ℕ} (F : MvPolynomial (Fin p) ℝ) :
    (fun x => MvPolynomial.eval x F) =
      fun x => ∑ α ∈ F.support, F.coeff α * monomial (Upper.exponentCoordinates α) x :=
  funext fun x => by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun α _ => by rw [monomial, monomialGen, Upper.exponentCoordinates_prod]

@[fun_prop] theorem polynomial_contDiff {p : ℕ} (F : MvPolynomial (Fin p) ℝ) :
    ContDiff ℝ ⊤ (fun x => MvPolynomial.eval x F) := by
  rw [polynomial_eq_monomials]; unfold monomial; fun_prop

theorem polynomial_iteratedFDeriv_monomial_sum {p r : ℕ} (F : MvPolynomial (Fin p) ℝ)
    (m : Fin p → ℝ) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v =
      ∑ α ∈ F.support, F.coeff α *
        iteratedFDeriv ℝ r (monomial (Upper.exponentCoordinates α)) m v := by
  rw [polynomial_eq_monomials, iteratedFDeriv_fun_sum_apply]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hf : ContDiffAt ℝ r (monomial (Upper.exponentCoordinates α)) m :=
      (monomialGen_contDiff _).contDiffAt.of_le le_top
    change (iteratedFDeriv ℝ r (F.coeff α • monomial _) m) v = _
    rw [iteratedFDeriv_const_smul_apply hf]; rfl
  · intro α _
    exact (contDiff_const.mul (monomialGen_contDiff (Upper.exponentCoordinates α))).contDiffAt.of_le le_top

end RoughRegime.PolynomialDerivatives
