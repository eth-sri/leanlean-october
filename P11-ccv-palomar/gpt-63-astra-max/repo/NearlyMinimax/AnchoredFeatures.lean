module

public import NearlyMinimax.Projection
public import NearlyMinimax.Ternary

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Concrete nonconstant centered monomials and their Lebesgue Gram matrix. -/

open Matrix MvPolynomial

/-- Exactly the nonconstant monomials of total degree at most `ℓ`. -/
abbrev AnchoredIndex (d ℓ : ℕ) :=
  {γ : PolynomialBox d ℓ // 0 < ∑ i, (γ i).val ∧ (∑ i, (γ i).val) ≤ ℓ}

section
variable {d ℓ : ℕ} (c : AnchoredIndex d ℓ → ℝ) (j : ℕ) (x z u w : Covariate d)
  (hu : u ∈ unitCube d) (hw : w ∈ unitCube d) (γ : AnchoredIndex d ℓ) (a : ℝ)
  (v : Covariate d)

def anchoredDegree : ℕ := ∑ i, (γ.val i).val

def anchoredExponent : Fin d →₀ ℕ :=
  polynomialBoxExponent γ.val

@[simp] theorem anchoredExponent_apply (i : Fin d) : anchoredExponent γ i = (γ.val i).val :=
  polynomial_box_exponent_apply γ.val

theorem anchoredExponent_injective :
    Function.Injective (anchoredExponent (d := d) (ℓ := ℓ)) := fun γ δ h =>
  Subtype.ext (polynomial_box_exponent_injective h)

def anchoredMonomial : ℝ :=
  ∏ i, (v i) ^ (γ.val i).val

def anchoredFeature : ℝ :=
  anchoredMonomial γ (w - u)

/-- The exact scale-`j` feature from the manuscript. -/
def dyadicAnchoredFeature : ℝ :=
  anchoredMonomial γ (fun i => (2 : ℝ) ^ j * (z i - x i))

theorem dyadicAnchoredFeature_scale :
    dyadicAnchoredFeature (j + 1) x z γ =
      (2 : ℝ) ^ anchoredDegree γ * dyadicAnchoredFeature j x z γ := by
  unfold dyadicAnchoredFeature
  rw [show (fun i => (2 : ℝ) ^ (j + 1) * (z i - x i)) =
    (fun i => 2 * ((2 : ℝ) ^ j * (z i - x i))) by grind]
  unfold anchoredMonomial anchoredDegree
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The fixed transport is diagonal, with precisely the paper's monomial factors. -/
def anchoredTransport (d ℓ : ℕ) : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  Matrix.diagonal (fun γ => (2 : ℝ) ^ (-(anchoredDegree γ : ℤ)))

theorem dyadicAnchoredFeature_transport :
    anchoredTransport d ℓ *ᵥ dyadicAnchoredFeature (j + 1) x z =
      dyadicAnchoredFeature j x z := by
  classical
  ext γ
  rw [anchoredTransport, mulVec_diagonal, dyadicAnchoredFeature_scale]
  simp

theorem anchoredMonomial_continuous :
    Continuous (anchoredMonomial γ) := by
  unfold anchoredMonomial
  fun_prop

theorem anchoredFeature_continuous :
    Continuous (fun z : Covariate d × Covariate d => anchoredFeature z.1 z.2 γ) := (anchoredMonomial_continuous γ).comp (continuous_snd.sub continuous_fst)

theorem anchoredMonomial_abs_le_one
    (hv : ∀ i, |v i| ≤ 1) : |anchoredMonomial γ v| ≤ 1 := by
  unfold anchoredMonomial
  rw [Finset.abs_prod]
  simp only [abs_pow]
  exact (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
    (fun i _ => (pow_le_pow_left₀ (abs_nonneg _) (hv i) _))).trans_eq
    (by simp)

include hu hw in
theorem anchoredFeature_abs_le_one :
    |anchoredFeature u w γ| ≤ 1 := by
  apply anchoredMonomial_abs_le_one
  intro i
  change |w i - u i| ≤ 1
  rw [abs_le]
  constructor <;> linarith [(hu i).1, (hu i).2, (hw i).1, (hw i).2]

/-- Coefficients in the concrete nonconstant monomial index set. -/
def anchoredPolynomial : MvPolynomial (Fin d) ℝ :=
  ∑ γ, monomial (anchoredExponent γ) (c γ)

theorem anchoredPolynomial_coeff : (anchoredPolynomial c).coeff (anchoredExponent γ) = c γ := by
  classical
  simp only [anchoredPolynomial, coeff_sum, coeff_monomial]
  have heq : ∀ δ : AnchoredIndex d ℓ, anchoredExponent δ = anchoredExponent γ ↔ δ = γ :=
    fun δ => ⟨fun h => anchoredExponent_injective h, fun h => congrArg anchoredExponent h⟩
  simp [*]

theorem anchoredPolynomial_eval :
    eval v (anchoredPolynomial c) = ∑ γ, c γ * anchoredMonomial γ v := by
  unfold anchoredPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem anchoredPolynomial_eq_zero_iff :
    anchoredPolynomial c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext γ
    simpa [anchoredPolynomial_coeff] using congrArg (fun P => P.coeff (anchoredExponent γ)) h
  · rintro rfl
    simp [anchoredPolynomial]

theorem unitCube_isCompact (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_eq_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

/-- The actual known Lebesgue Gram, with no positivity hypothesis built into its definition. -/
def anchoredGram :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  fun γ δ => ∫ w, anchoredFeature u w γ * anchoredFeature u w δ ∂cubeVolume d

theorem anchoredFeature_product_integrable (δ : AnchoredIndex d ℓ) :
    Integrable (fun w => anchoredFeature u w γ * anchoredFeature u w δ) (cubeVolume d) := by
  apply ContinuousOn.integrableOn_compact (unitCube_isCompact d)
  exact (((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).mul
    ((anchoredMonomial_continuous δ).comp (continuous_id.sub continuous_const))).continuousOn

end

variable {d ℓ : ℕ} (u : Covariate d) (c : AnchoredIndex d ℓ → ℝ)

theorem anchoredGram_isHermitian :
    (anchoredGram (ℓ := ℓ) u).IsHermitian := by
  ext γ δ
  simp only [conjTranspose_apply, star_trivial, anchoredGram]
  grind

theorem anchoredGram_quadratic :
    c ⬝ᵥ (anchoredGram u *ᵥ c) =
      ∫ w, (∑ γ, c γ * anchoredFeature u w γ) ^ 2 ∂cubeVolume d := by
  classical
  have heq : (fun w => (∑ γ, c γ * anchoredFeature u w γ) ^ 2) =
      (fun w => ∑ γ, ∑ δ, c γ *
        (anchoredFeature u w γ * anchoredFeature u w δ) * c δ) := by
    funext w
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro γ hγ
    rw [Finset.mul_sum]
    grind
  rw [heq, integral_finset_sum]
  · simp only [dotProduct, mulVec, Finset.mul_sum, anchoredGram]
    apply Finset.sum_congr rfl
    intro γ hγ
    rw [integral_finset_sum]
    · simp_rw [integral_mul_const, integral_const_mul]
      ring
    · intro δ hδ
      exact ((anchoredFeature_product_integrable u γ δ).const_mul (c γ)).mul_const (c δ)
  · intro γ hγ
    exact integrable_finset_sum _ (fun δ hδ =>
      ((anchoredFeature_product_integrable u γ δ).const_mul (c γ)).mul_const (c δ))

/-- The known anchored Gram is positive definite for every anchor, including
all boundary anchors, since translation preserves monomial independence. -/
theorem anchoredGram_posDef :
    (anchoredGram (ℓ := ℓ) u).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (anchoredGram_isHermitian u)
  intro c hc
  simp only [star_trivial]
  rw [anchoredGram_quadratic]
  classical
  let f := fun w => ∑ γ, c γ * anchoredFeature u w γ
  have hf : Continuous f := by
    unfold f
    apply continuous_finset_sum
    intro γ hγ
    exact ((anchoredMonomial_continuous γ).comp
      (continuous_id.sub continuous_const)).const_mul (c γ)
  change 0 < ∫ w, f w ^ 2 ∂cubeVolume d
  by_contra hnot
  have hz := le_antisymm (le_of_not_gt hnot) (integral_nonneg (fun w => sq_nonneg (f w)))
  have hae :=
    ((integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (f w))
      (ContinuousOn.integrableOn_compact (unitCube_isCompact d) (hf.pow 2).continuousOn)).mp hz).mono
      (fun w hw => (sq_eq_zero_iff.mp hw))
  let U : Set (Covariate d) := univ.pi (fun _ => Ioo (0 : ℝ) 1)
  have hsub : U ⊆ unitCube d := by
    intro w hw i
    grind
  have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae) (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)) hf.continuousOn continuous_const.continuousOn
  refine hc ((anchoredPolynomial_eq_zero_iff c).mp ?_)
  apply MvPolynomial.funext_set (fun i : Fin d => Ioo (-u i) (1 - u i))
    (fun i => Ioo_infinite (by linarith))
  intro v hv
  have hvU : (fun i => v i + u i) ∈ U := by
    intro i hi
    have hi' := hv i (mem_univ i)
    constructor <;> linarith [hi'.1, hi'.2]
  have hfv := heq hvU
  have hs : (fun i => v i + u i) - u = v := by
    funext i
    simp
  simp only [Pi.zero_apply, f, anchoredFeature, hs] at hfv
  rw [anchoredPolynomial_eval]
  exact hfv
end

section
/-! Uniform compact bounds and density comparison for the concrete anchored Gram. -/

open Matrix MvPolynomial

abbrev AnchoredCoefficientSpace (d ℓ : ℕ) := EuclideanSpace ℝ (AnchoredIndex d ℓ)

section
variable {d ℓ : ℕ} (u : Covariate d) (a : ℝ) (c : AnchoredCoefficientSpace d ℓ)

def anchoredQuadratic : ℝ :=
  c.ofLp ⬝ᵥ (anchoredGram u *ᵥ c.ofLp)

theorem anchoredGram_entry_continuous (γ δ : AnchoredIndex d ℓ) :
    Continuous (fun u => anchoredGram u γ δ) := continuous_parametric_integral_of_continuous
    ((anchoredFeature_continuous γ).mul (anchoredFeature_continuous δ))
    (unitCube_isCompact d)

theorem anchoredQuadratic_continuous :
    Continuous (fun z : Covariate d × AnchoredCoefficientSpace d ℓ =>
      anchoredQuadratic z.1 z.2) := by
  change Continuous (fun z : Covariate d × AnchoredCoefficientSpace d ℓ =>
    ∑ γ, z.2 γ * ∑ δ, anchoredGram z.1 γ δ * z.2 δ)
  apply continuous_finset_sum
  intro γ hγ
  apply Continuous.mul ((PiLp.continuous_apply 2 _ γ).comp continuous_snd)
  apply continuous_finset_sum
  intro δ hδ
  exact ((anchoredGram_entry_continuous γ δ).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ δ).comp continuous_snd)

/-- Compactness supplies uniform positive lower and finite upper bounds on
all anchor Grams. These constants are proved to exist from concrete monomials. -/
theorem anchoredGram_uniform_bounds [Nonempty (AnchoredIndex d ℓ)] :
    ∃ cB CB : ℝ, 0 < cB ∧ 0 < CB ∧
      ∀ u ∈ unitCube d, ∀ c : AnchoredCoefficientSpace d ℓ,
        cB * ‖c‖ ^ 2 ≤ anchoredQuadratic u c ∧
        anchoredQuadratic u c ≤ CB * ‖c‖ ^ 2 := by
  classical
  let S : Set (Covariate d × AnchoredCoefficientSpace d ℓ) :=
    unitCube d ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := (unitCube_isCompact d).prod (isCompact_sphere 0 1)
  let γ : AnchoredIndex d ℓ := Classical.choice inferInstance
  have hSne : S.Nonempty := by
    refine ⟨(0, EuclideanSpace.single γ 1), ?_, ?_⟩
    · intro i; simp
    simp
  obtain ⟨zmin, hzmin, hmin⟩ := hS.exists_isMinOn hSne anchoredQuadratic_continuous.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hS.exists_isMaxOn hSne anchoredQuadratic_continuous.continuousOn
  have hzminne : zmin.2 ≠ 0 := by
    intro he
    have hh := hzmin.2
    simp [Metric.mem_sphere, he] at hh
  have hcB : 0 < anchoredQuadratic zmin.1 zmin.2 := by
    have h := (anchoredGram_posDef (ℓ := ℓ) zmin.1).dotProduct_mulVec_pos (by
        intro h
        apply hzminne
        exact PiLp.ext (fun i => congrFun h i))
    positivity
  refine ⟨anchoredQuadratic zmin.1 zmin.2, max 1 (anchoredQuadratic zmax.1 zmax.2),
    hcB, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu c
  by_cases hc : c = 0
  · subst c
    simp [anchoredQuadratic]
  have hn := norm_pos_iff.mpr hc
  let c' := ‖c‖⁻¹ • c
  have hnorm : ‖c'‖ = 1 := by
    simp [c', norm_smul, Real.norm_eq_abs, abs_of_pos hn, hn.ne', inv_mul_cancel₀]
  have huc : (u, c') ∈ S := ⟨hu, by simp [*]⟩
  have hup := (hmax huc).trans (le_max_right 1 _)
  have hrestore : ‖c‖ • c' = c := by
    dsimp [c']
    simp [*]
  have hscale : anchoredQuadratic u c = ‖c‖ ^ 2 * anchoredQuadratic u c' := by
    apply Eq.trans (congrArg _ hrestore.symm)
    let a := ‖c‖
    change (∑ γ, (a * c' γ) * ∑ δ, anchoredGram u γ δ * (a * c' δ)) =
      a ^ 2 * ∑ γ, c' γ * ∑ δ, anchoredGram u γ δ * c' δ
    simp_rw [Finset.mul_sum]
    ring
  rw [hscale]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmin huc) (sq_nonneg ‖c‖)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hup (sq_nonneg ‖c‖)

end

variable {d ℓ : ℕ} (u : Covariate d) (p : Covariate d → ℝ) (hpmeas : Measurable p)
  {a b : ℝ} (ha : 0 ≤ a) (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b)

/-- Density-weighted actual population Gram on the normalized cube. -/
def anchoredDensityGram :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  fun γ δ => ∫ w, p w * (anchoredFeature u w γ * anchoredFeature u w δ) ∂cubeVolume d

theorem anchoredDensityGram_isHermitian : (anchoredDensityGram (ℓ := ℓ) u p).IsHermitian := by
  ext γ δ
  simp only [conjTranspose_apply, star_trivial, anchoredDensityGram]
  grind

include hpmeas hp

variable {p}

theorem anchoredDensityGram_product_integrable
    (γ δ : AnchoredIndex d ℓ) :
    Integrable (fun w => p w * (anchoredFeature u w γ * anchoredFeature u w δ))
      (cubeVolume d) := by
  apply (anchoredFeature_product_integrable u γ δ).bdd_mul hpmeas.aestronglyMeasurable
  exact hp.mono (fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith)

omit hp
include ha

/-- Density bounds yield the exact quadratic-form comparison in Lemma U1(3). -/
theorem anchoredDensityGram_quadratic_bounds
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) (c : AnchoredIndex d ℓ → ℝ) :
    a * (c ⬝ᵥ (anchoredGram u *ᵥ c)) ≤ c ⬝ᵥ (anchoredDensityGram u p *ᵥ c) ∧
      c ⬝ᵥ (anchoredDensityGram u p *ᵥ c) ≤ b * (c ⬝ᵥ (anchoredGram u *ᵥ c)) := by
  have hp0 : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b :=
    hp.mono (fun w hw => ⟨ha.trans hw.1, hw.2⟩)
  let f := fun w => (∑ γ, c γ * anchoredFeature u w γ) ^ 2
  have hf : Continuous f := by
    unfold f
    apply Continuous.pow
    apply continuous_finset_sum
    intro γ hγ
    exact ((anchoredMonomial_continuous γ).comp
      (continuous_id.sub continuous_const)).const_mul (c γ)
  have hi : Integrable f (cubeVolume d) :=
    ContinuousOn.integrableOn_compact (unitCube_isCompact d) hf.continuousOn
  have hpi : Integrable (fun w => p w * f w) (cubeVolume d) := by
    apply hi.bdd_mul hpmeas.aestronglyMeasurable
    exact hp0.mono (fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith)
  have anchoredDensityGram_quadratic :
      c ⬝ᵥ (anchoredDensityGram u p *ᵥ c) =
        ∫ w, p w * (∑ γ, c γ * anchoredFeature u w γ) ^ 2 ∂cubeVolume d := by
    classical
    have heq : (fun w => p w * (∑ γ, c γ * anchoredFeature u w γ) ^ 2) =
        (fun w => ∑ γ, ∑ δ, c γ *
          (p w * (anchoredFeature u w γ * anchoredFeature u w δ)) * c δ) := by
      funext w
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [Finset.mul_sum, Finset.mul_sum]
      grind
    rw [heq, integral_finset_sum]
    · change (∑ γ, c γ * ∑ δ, anchoredDensityGram u p γ δ * c δ) = _
      simp only [Finset.mul_sum, anchoredDensityGram]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [integral_finset_sum]
      · simp_rw [integral_mul_const, integral_const_mul]
        ring
      · intro δ hδ
        exact ((anchoredDensityGram_product_integrable u hpmeas hp0 γ δ).const_mul
          (c γ)).mul_const (c δ)
    · intro γ hγ
      exact integrable_finset_sum _ (fun δ hδ =>
        ((anchoredDensityGram_product_integrable u hpmeas hp0 γ δ).const_mul
          (c γ)).mul_const (c δ))
  rw [anchoredGram_quadratic, anchoredDensityGram_quadratic,
    ← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono_ae (hi.const_mul a) hpi (hp.mono (fun w hw =>
      mul_le_mul_of_nonneg_right hw.1 (sq_nonneg _)))
  · exact integral_mono_ae hpi (hi.const_mul b) (hp.mono (fun w hw =>
      mul_le_mul_of_nonneg_right hw.2 (sq_nonneg _)))

end

section
/-! Genuine whitening and spectral localization of the population anchored Gram. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {d ℓ : ℕ} (u : Covariate d) (p : Covariate d → ℝ) (hpmeas : Measurable p)
  {a b : ℝ} (ha : 0 ≤ a) (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b)

/-- The inverse positive square root of the known Lebesgue Gram. -/
def anchoredWhitening :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  (CFC.sqrt (anchoredGram u))⁻¹

theorem anchoredGram_sqrt_isUnit :
    IsUnit (CFC.sqrt (anchoredGram (ℓ := ℓ) u)) :=
  (CFC.isUnit_sqrt_iff _ (anchoredGram_posDef u).posSemidef.nonneg).mpr
    (anchoredGram_posDef u).isUnit

theorem anchoredWhitening_isHermitian :
    (anchoredWhitening (ℓ := ℓ) u).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (anchoredGram u))).isHermitian.inv

theorem anchoredWhitening_gram_identity :
    anchoredWhitening (ℓ := ℓ) u * anchoredGram u * anchoredWhitening u = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)
  apply Eq.trans (congrArg (fun M => anchoredWhitening u * M * anchoredWhitening u)
    (CFC.sqrt_mul_sqrt_self (anchoredGram u) (anchoredGram_posDef u).posSemidef.nonneg).symm)
  unfold anchoredWhitening
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul,
    Matrix.mul_nonsing_inv _ hdet]

/-- The symmetric whitened population matrix used in the inverse approximation. -/
def anchoredWhitenedGram :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  anchoredWhitening u * anchoredDensityGram u p * anchoredWhitening u

theorem anchoredWhitenedGram_isHermitian : (anchoredWhitenedGram (ℓ := ℓ) u p).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul (anchoredWhitening (ℓ := ℓ) u)
    (anchoredDensityGram_isHermitian u p)
  rw [(anchoredWhitening_isHermitian u).eq] at h
  exact h

include hpmeas ha hp

/-- Whitening converts the proved density Gram sandwich into scalar-matrix bounds. -/
theorem anchoredWhitenedGram_sandwich :
    a • (1 : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ) ≤ anchoredWhitenedGram u p ∧
      anchoredWhitenedGram u p ≤ b • (1 : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ) := by
  have h :
      (anchoredDensityGram (ℓ := ℓ) u p - a • anchoredGram u).PosSemidef ∧
        (b • anchoredGram u - anchoredDensityGram (ℓ := ℓ) u p).PosSemidef := by
    constructor
    · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((anchoredDensityGram_isHermitian u p).sub
          ((anchoredGram_isHermitian u).smul (by simp [IsSelfAdjoint])))
      intro c
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact sub_nonneg.mpr (anchoredDensityGram_quadratic_bounds u hpmeas ha hp c).1
    · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (((anchoredGram_isHermitian u).smul (by simp [IsSelfAdjoint])).sub
          (anchoredDensityGram_isHermitian u p))
      intro c
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact sub_nonneg.mpr (anchoredDensityGram_quadratic_bounds u hpmeas ha hp c).2
  constructor
  · have hlo := h.1.conjTranspose_mul_mul_same (anchoredWhitening u)
    rw [(anchoredWhitening_isHermitian u).eq] at hlo
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      anchoredWhitening_gram_identity] at hlo
    exact hlo
  · have hup := h.2.conjTranspose_mul_mul_same (anchoredWhitening u)
    rw [(anchoredWhitening_isHermitian u).eq] at hup
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      anchoredWhitening_gram_identity] at hup
    exact hup

/-- The actual normalized population Gram has spectrum in the density interval. -/
theorem anchoredWhitenedGram_spectrum :
    spectrum ℝ (anchoredWhitenedGram (ℓ := ℓ) u p) ⊆ Set.Icc a b := by
  have hs := anchoredWhitenedGram_sandwich (ℓ := ℓ) u p hpmeas ha hp
  have hup : anchoredWhitenedGram u p ≤
      algebraMap ℝ (Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ) b := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hs.2
  intro t ht
  refine ⟨(algebraMap_le_iff_le_spectrum (anchoredWhitenedGram_isHermitian u p)).mp ?_ t ht,
    (le_algebraMap_iff_spectrum_le (anchoredWhitenedGram_isHermitian u p)).mp hup t ht⟩
  simpa only [Algebra.algebraMap_eq_smul_one] using hs.1

/-- A genuine matrix unit implementing the population similarity transform. -/
def anchoredSimilarityUnit :
    (Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ)ˣ :=
  (anchoredGram_sqrt_isUnit (ℓ := ℓ) u).unit⁻¹

omit hpmeas ha hp

@[simp] theorem anchoredSimilarityUnit_val :
    (anchoredSimilarityUnit (ℓ := ℓ) u).val = anchoredWhitening u := by
  rw [anchoredSimilarityUnit, Matrix.coe_units_inv, IsUnit.unit_spec]
  rfl

@[simp] theorem anchoredSimilarityUnit_inv_val :
    ((anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹).val = CFC.sqrt (anchoredGram u) := rfl

theorem anchoredWhitening_square :
    (anchoredGram (ℓ := ℓ) u)⁻¹ = anchoredWhitening u * anchoredWhitening u := by
  apply Eq.trans (congrArg Inv.inv (CFC.sqrt_mul_sqrt_self (anchoredGram u)
    (anchoredGram_posDef u).posSemidef.nonneg).symm)
  exact Matrix.mul_inv_rev _ _

/-- The actual preconditioned Gram is similar to the Hermitian spectral matrix. -/
theorem anchored_preconditioned_similarity :
    ((anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹).val *
      ((anchoredGram u)⁻¹ * anchoredDensityGram u p) *
      (anchoredSimilarityUnit (ℓ := ℓ) u).val = anchoredWhitenedGram u p := by
  rw [anchoredSimilarityUnit_val, anchoredSimilarityUnit_inv_val, anchoredWhitening_square (ℓ := ℓ) u]
  simp only [← Matrix.mul_assoc, anchoredWhitenedGram]
  rw [show CFC.sqrt (anchoredGram u) * anchoredWhitening u = 1 by
    exact Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)), one_mul]

theorem anchoredGram_continuous :
    Continuous (anchoredGram (d := d) (ℓ := ℓ)) :=
  continuous_matrix anchoredGram_entry_continuous

theorem anchoredGram_sqrt_continuous :
    Continuous (fun u : Covariate d => CFC.sqrt (anchoredGram (ℓ := ℓ) u)) := CFC.continuousOn_sqrt.comp_continuous anchoredGram_continuous
    (fun u => (anchoredGram_posDef u).posSemidef.nonneg)

theorem anchoredWhitening_continuous :
    Continuous (anchoredWhitening (d := d) (ℓ := ℓ)) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)
  have hinv : ContinuousAt Ring.inverse (CFC.sqrt (anchoredGram (ℓ := ℓ) u)).det := by
    measurability
  exact (continuousAt_matrix_inv _ hinv).comp (f := fun v : Covariate d => CFC.sqrt (anchoredGram (ℓ := ℓ) v))
    (x := u) (anchoredGram_sqrt_continuous.continuousAt (x := u))

end

section
/-! Quantitative geometry of the exact nonconstant monomial feature vector. -/

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d ℓ : ℕ} (u w : Covariate d) (hu : u ∈ unitCube d) (hw : w ∈ unitCube d)
  (γ : AnchoredIndex d ℓ) {v : Covariate d} (hv : ∀ i, |v i| ≤ 1)

/-- Each coordinate is bounded by the manuscript's Euclidean norm. -/
theorem abs_coordinate_le_euclideanNorm {i : Fin d} :
    |v i| ≤ euclideanNorm v := by
  simpa only [Real.sqrt_sq_eq_abs, euclideanNorm] using Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

include hv

theorem anchoredMonomial_abs_le_euclideanNorm :
    |anchoredMonomial γ v| ≤ euclideanNorm v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, |anchoredMonomial γ v| ≤ |v i| := by
    classical
    obtain ⟨i, hi, hip⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (ne_of_gt γ.property.1 : (∑ i, (γ.val i).val) ≠ 0)
    have hpow : |v i| ^ (γ.val i).val ≤ |v i| := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hip
      rw [hk, pow_succ]
      have hle : |v i| ^ k ≤ 1 := by
        bound
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (abs_nonneg (v i))
    have hrest : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        |v j| ^ (γ.val j).val) ≤ 1 := (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (abs_nonneg _) _)
        (fun j _ => (pow_le_pow_left₀ (abs_nonneg _) (hv j) _))).trans_eq (by simp)
    refine ⟨i, ?_⟩
    unfold anchoredMonomial
    rw [Finset.abs_prod]
    simp only [abs_pow]
    rw [← Finset.prod_erase_mul _ _ hi]
    exact (mul_le_mul_of_nonneg_right hrest (pow_nonneg (abs_nonneg (v i)) _)).trans
      (by linarith)
  exact hi.trans (abs_coordinate_le_euclideanNorm)

omit hv
include hu hw

omit hu hw

/-- Every monomial transport factor is at most one half. -/
theorem anchoredTransport_entry_bound :
    |(2 : ℝ) ^ (-(anchoredDegree γ : ℤ))| ≤ 1 / 2 := by
  rw [_root_.zpow_neg, zpow_natCast, abs_inv, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa only [one_div] using
    (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2 ^ anchoredDegree γ) (by norm_num)).mpr (by
        bound)

end

end

section
/-! Actual bounded vector moments for normalized population inverse pilots. -/

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d ℓ : ℕ} (u : Covariate d) (hu : u ∈ unitCube d) (p g : Covariate d → ℝ)
  {b F : ℝ} (hb : 0 ≤ b) (hF : 0 ≤ F) (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b)
  (hg : ∀ w ∈ unitCube d, |g w| ≤ F)

/-- The normalized scalar-feature moment before known-Gram preconditioning. -/
def anchoredVectorMoment : AnchoredIndex d ℓ → ℝ :=
  fun γ => ∫ w, p w * anchoredFeature u w γ * g w ∂cubeVolume d

/-- The actual density and regression vector moments in the manuscript. -/
def anchoredPreconditionedMoment : AnchoredIndex d ℓ → ℝ :=
  (anchoredGram u)⁻¹ *ᵥ anchoredVectorMoment u p g

include hu hb hF hp hg

variable {g}

theorem anchoredVectorMoment_norm_bound :
    ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g)‖ ≤
      Real.sqrt (Fintype.card (AnchoredIndex d ℓ) : ℝ) * (b * F) := by
  let v := (EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g)
  change ‖v‖ ≤ _
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hb hF)
  · trans ∑ _γ : AnchoredIndex d ℓ, (b * F) ^ 2
    · apply Finset.sum_le_sum
      intro γ hγ
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change |anchoredVectorMoment u p g γ| ≤ b * F
      let := cubeVolume_isProbability d
      have hbound : ∀ᵐ w ∂cubeVolume d,
          ‖p w * anchoredFeature u w γ * g w‖ ≤ b * F := by
        filter_upwards [hp, ae_restrict_mem (show MeasurableSet (unitCube d) from
          (unitCube_isCompact d).isClosed.measurableSet)] with w hw hcube
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw.1]
        have hφ := anchoredFeature_abs_le_one u w hu hcube γ
        have hφ0 := abs_nonneg (anchoredFeature u w γ)
        have hg0 := abs_nonneg (g w)
        calc
          p w * |anchoredFeature u w γ| * |g w| ≤ b * 1 * F :=
            mul_le_mul (mul_le_mul hw.2 hφ hφ0 hb) (hg w hcube) hg0 (mul_nonneg hb (by norm_num))
          _ = b * F := by ring
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
        anchoredVectorMoment]
        using norm_integral_le_of_norm_le_const hbound
    trans (Fintype.card (AnchoredIndex d ℓ) : ℝ) * (b * F) ^ 2
    · simp
    grind

omit hu hb hF hp hg

/-- The actual known-Gram inverse has a fixed finite bound on all cube anchors. -/
theorem anchoredGram_inverse_uniform_bound :
    ∃ N : ℝ, 0 < N ∧ ∀ u ∈ unitCube d, ‖(anchoredGram (ℓ := ℓ) u)⁻¹‖ ≤ N := by
  have hc : Continuous (fun u : Covariate d => (anchoredGram (ℓ := ℓ) u)⁻¹) := by
    rw [funext anchoredWhitening_square]
    exact (anchoredWhitening_continuous (d := d) (ℓ := ℓ)).mul anchoredWhitening_continuous
  obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image hc.norm.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu
  exact (hM (mem_image_of_mem _ hu)).trans (le_max_right _ _)

include hb hF

end

section
/-! Finite global-coordinate expansions for actual anchor-dependent raw features. -/

open Matrix MvPolynomial

section
variable {d ℓ : ℕ} (j : ℕ) (x z : Covariate d) (γ : AnchoredIndex d ℓ)

/-- The exact centered scaled feature as a polynomial in the observation covariates. -/
def dyadicFeaturePolynomial : MvPolynomial (Fin d) ℝ :=
  ∏ i, (C ((2 : ℝ) ^ j) * (X i - C (x i))) ^ (γ.val i).val

theorem dyadicFeaturePolynomial_eval :
    eval z (dyadicFeaturePolynomial j x γ) = dyadicAnchoredFeature j x z γ := by
  simp only [dyadicFeaturePolynomial, map_prod, map_pow, map_mul, map_sub, eval_C, eval_X,
    dyadicAnchoredFeature, anchoredMonomial]

theorem dyadicFeaturePolynomial_degree : (dyadicFeaturePolynomial j x γ).totalDegree ≤ ℓ := by
  unfold dyadicFeaturePolynomial
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  apply (Finset.sum_le_sum _).trans γ.property.2
  intro i hi
  have hlinear : (C ((2 : ℝ) ^ j) * (X i - C (x i))).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_pow _ _).trans (by bound)

end

section
variable {X σ ι : Type*} [TopologicalSpace X] (P : X → MvPolynomial σ ℝ)

/-- Coefficientwise continuity of a polynomial family; this does not require
choosing an auxiliary topology on the infinite polynomial ring. -/
def PolynomialCoefficientContinuous : Prop := ∀ e, Continuous (fun x => (P x).coeff e)

theorem polynomialCoefficientContinuous_const
    {P : MvPolynomial σ ℝ} : PolynomialCoefficientContinuous (fun _ : X => P) :=
  fun _ => continuous_const

theorem polynomialCoefficientContinuous_C
    [DecidableEq σ] {g : X → ℝ} (hg : Continuous g) :
    PolynomialCoefficientContinuous (fun x => C (g x) : X → MvPolynomial σ ℝ) := by
  intro e
  simp only [coeff_C]
  by_cases he : 0 = e
  · simp [*]
  · simp only [he, if_false]
    fun_prop

theorem polynomialCoefficientContinuous_mul
    [DecidableEq σ] {P Q : X → MvPolynomial σ ℝ}
    (hP : PolynomialCoefficientContinuous P) (hQ : PolynomialCoefficientContinuous Q) :
    PolynomialCoefficientContinuous (fun x => P x * Q x) := by
  intro e
  simp only [coeff_mul]
  apply continuous_finset_sum
  intro v hv
  exact (hP v.1).mul (hQ v.2)

theorem polynomialCoefficientContinuous_sub (Q : X → MvPolynomial σ ℝ)
    (hP : PolynomialCoefficientContinuous P) (hQ : PolynomialCoefficientContinuous Q) :
    PolynomialCoefficientContinuous (fun x => P x - Q x) := by
  intro e
  simp only [coeff_sub]
  exact (hP e).sub (hQ e)

theorem polynomialCoefficientContinuous_pow
    [DecidableEq σ] (P : X → MvPolynomial σ ℝ)
    (hP : PolynomialCoefficientContinuous P) (n : ℕ) :
    PolynomialCoefficientContinuous (fun x => P x ^ n) := by
  induction n with
  | zero => exact polynomialCoefficientContinuous_const
  | succ n hn =>
    simp_rw [pow_succ]
    exact polynomialCoefficientContinuous_mul hn hP

theorem polynomialCoefficientContinuous_prod
    [DecidableEq σ] {s : Finset ι} {P : ι → X → MvPolynomial σ ℝ}
    (hP : ∀ i ∈ s, PolynomialCoefficientContinuous (P i)) :
    PolynomialCoefficientContinuous (fun x => ∏ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCoefficientContinuous_const (X := X)
  | @insert i s hi hs =>
    simp_rw [Finset.prod_insert hi]
    exact polynomialCoefficientContinuous_mul (hP i (Finset.mem_insert_self i s))
      (hs (fun j hj => hP j (Finset.mem_insert_of_mem hj)))

end

variable {d ℓ : ℕ} {j : ℕ} {γ δ : AnchoredIndex d ℓ} (e : Fin d →₀ ℕ)

/-- All actual anchor-dependent coefficients used in a factorial lift are Borel. -/
theorem dyadicFeaturePolynomial_coeff_continuous :
    Continuous (fun x : Covariate d => (dyadicFeaturePolynomial j x γ).coeff e) := by
  unfold dyadicFeaturePolynomial
  apply polynomialCoefficientContinuous_prod ?_ e
  intro i hi
  apply polynomialCoefficientContinuous_pow
  apply polynomialCoefficientContinuous_mul
  · exact polynomialCoefficientContinuous_const
  · apply polynomialCoefficientContinuous_sub
    · exact polynomialCoefficientContinuous_const
    · exact polynomialCoefficientContinuous_C (continuous_apply i)

end

section
/-! Exact spanning by nonconstant centered monomials, including scaled anchors. -/

open MvPolynomial Matrix

variable {d ℓ : ℕ} (u a : Covariate d) (h : ℝ) {P : MvPolynomial (Fin d) ℝ}
  (hP : P.totalDegree ≤ ℓ)

/-- A finite explicit polynomial pullback under `v ↦ a+h v`. -/
def affinePullbackPolynomial (ℓ : ℕ) (a : Covariate d) (h : ℝ)
    (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ γ : PolynomialBox d ℓ, C (P.coeff (polynomialBoxExponent γ)) *
    ∏ i, (C (a i) + C h * X i) ^ (γ i).val

include hP

theorem affinePullbackPolynomial_eval
    (v : Covariate d) :
    eval v (affinePullbackPolynomial ℓ a h P) = eval (fun i => a i + h * v i) P := by
  rw [polynomial_box_evaluation hP]
  simp only [affinePullbackPolynomial, map_sum, map_mul, map_prod, map_pow, map_add,
    eval_C, eval_X]

/-- Every polynomial of the correct degree vanishing at its anchor has an
exact centered monomial representation on all of the ambient space. -/
theorem polynomial_centered_representation
    (hu : eval u P = 0) :
    ∃ c : AnchoredIndex d ℓ → ℝ, ∀ z : Covariate d,
      eval z P = ∑ γ, c γ * anchoredFeature u z γ := by
  let Q := affinePullbackPolynomial ℓ u 1 P
  have hQ : (affinePullbackPolynomial ℓ u 1 P).totalDegree ≤ ℓ := by
    unfold affinePullbackPolynomial
    apply MvPolynomial.totalDegree_finsetSum_le
    intro γ hγ
    by_cases hc : P.coeff (polynomialBoxExponent γ) = 0
    · simp [hc]
    have hs := (le_totalDegree (mem_support_iff.mpr hc)).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
    simp only [polynomial_box_exponent_apply] at hs
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
    apply (Finset.sum_le_sum _).trans hs
    intro i hi
    have hl : (C (u i) + C 1 * X i).totalDegree ≤ 1 := by
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (by simp)
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simp
    exact (MvPolynomial.totalDegree_pow _ _).trans (by bound)
  have hQ0 : Q.coeff 0 = 0 := by
    rw [← constantCoeff_eq, ← eval_zero]
    simpa only [Pi.zero_apply, mul_zero, add_zero, hu, Q] using affinePullbackPolynomial_eval u 1 hP 0
  refine ⟨fun γ => Q.coeff (anchoredExponent γ), ?_⟩
  intro z
  have he := affinePullbackPolynomial_eval u 1 hP (z - u)
  have hz : (fun i => u i + 1 * (z - u) i) = z := by
    simp
  rw [hz] at he
  have polynomial_as_anchored_sum :
      Q = anchoredPolynomial (fun γ : AnchoredIndex d ℓ => Q.coeff (anchoredExponent γ)) := by
    classical
    let pred : PolynomialBox d ℓ → Prop := fun γ =>
      0 < ∑ i, (γ i).val ∧ (∑ i, (γ i).val) ≤ ℓ
    let f : PolynomialBox d ℓ → MvPolynomial (Fin d) ℝ := fun γ =>
      monomial (polynomialBoxExponent γ) (Q.coeff (polynomialBoxExponent γ))
    have hz : ∀ γ, ¬ pred γ → f γ = 0 := by
      intro γ hγ
      have hn : Q.coeff (polynomialBoxExponent γ) = 0 := by
        by_contra hc
        have hs := (le_totalDegree (mem_support_iff.mpr hc)).trans hQ
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
        simp only [polynomial_box_exponent_apply] at hs
        refine hγ ⟨?_, hs⟩
        by_contra hnot
        have hs0 : (∑ i, (γ i).val) = 0 := by omega
        have he : polynomialBoxExponent γ = 0 := by
          ext i
          have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (γ j).val) (Finset.mem_univ i)
          rw [hs0] at hi
          simp only [polynomial_box_exponent_apply, Finsupp.zero_apply]
          omega
        rw [he, hQ0] at hc
        exact hc rfl
      grind
    have hsum := Fintype.sum_subtype_add_sum_subtype pred f
    have hc : (∑ γ : {γ : PolynomialBox d ℓ // ¬ pred γ}, f γ.val) = 0 := by
      apply Finset.sum_eq_zero
      grind
    rw [hc, add_zero] at hsum
    exact Eq.trans (polynomial_as_box_sum hQ) hsum.symm
  apply Eq.trans he.symm
  apply Eq.trans (congrArg (eval (z - u)) polynomial_as_anchored_sum)
  exact anchoredPolynomial_eval _ (z - u)
end

/-! The exact stars-and-bars cardinality of the paper's nonconstant features. -/

abbrev TotalDegreeIndex (d ℓ : ℕ) :=
  {γ : PolynomialBox d ℓ // (∑ i, (γ i).val) ≤ ℓ}

def totalDegreeSlackEquiv (d ℓ : ℕ) :
    TotalDegreeIndex d ℓ ≃ {v : Option (Fin d) → ℕ // ∑ i, v i = ℓ} where
  toFun γ := ⟨fun i => i.casesOn (ℓ - ∑ j, (γ.val j).val) (fun j => (γ.val j).val), by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel γ.property⟩
  invFun v := ⟨fun i => ⟨v.val (some i), by
    have hi : v.val (some i) ≤ ∑ j, v.val j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [v.property] at hi
    omega⟩, by
      have h := v.property
      rw [Fintype.sum_option] at h
      exact Nat.le.intro (by simpa [Nat.add_comm] using h)⟩
  left_inv γ := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ℓ - ∑ j, v.val (some j) = v.val none
      have h := v.property
      rw [Fintype.sum_option] at h
      omega
    | some i => rfl

def anchoredNonzeroEquiv (d ℓ : ℕ) : AnchoredIndex d ℓ ≃
    {γ : TotalDegreeIndex d ℓ // ¬ (∑ i, (γ.val i).val) = 0} where
  toFun γ := ⟨⟨γ.val, γ.property.2⟩, ne_of_gt γ.property.1⟩
  invFun γ := ⟨γ.val.val, Nat.pos_of_ne_zero γ.property, γ.val.property⟩
  left_inv γ := by rfl
  right_inv γ := by rfl

/-- The concrete feature dimension is exactly the manuscript's `q_s - 1`. -/
theorem anchoredIndex_card (d ℓ : ℕ) :
    Fintype.card (AnchoredIndex d ℓ) = (d + ℓ).choose d - 1 := by
  classical
  letI : Unique {γ : TotalDegreeIndex d ℓ // (∑ i, (γ.val i).val) = 0} :=
    { default := ⟨⟨fun _ => 0, by simp⟩, by simp⟩
      uniq := fun γ => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hi : (γ.val.val i).val ≤ ∑ j, (γ.val.val j).val :=
          Finset.single_le_sum (f := fun j => (γ.val.val j).val)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [γ.property] at hi
        exact Nat.eq_zero_of_le_zero hi }
  have totalDegreeIndex_card : Fintype.card (TotalDegreeIndex d ℓ) = (d + ℓ).choose d := by
    rw [Fintype.card_congr
      ((totalDegreeSlackEquiv d ℓ).trans (Sym.equivNatSumOfFintype (Option (Fin d)) ℓ).symm), Sym.card_sym_eq_choose]
    simp only [Fintype.card_option, Fintype.card_fin]
    have h : d + 1 + ℓ - 1 = d + ℓ := by omega
    rw [h]
    have hc := Nat.choose_symm (show ℓ ≤ d + ℓ by omega)
    grind
  rw [Fintype.card_congr (anchoredNonzeroEquiv d ℓ),
    Fintype.card_subtype_compl, totalDegreeIndex_card]
  have hz : Fintype.card {γ : TotalDegreeIndex d ℓ // (∑ i, (γ.val i).val) = 0} = 1 :=
    Fintype.card_unique
  omega

end NearlyMinimax
