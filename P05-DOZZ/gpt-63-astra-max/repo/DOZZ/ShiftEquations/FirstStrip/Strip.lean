/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.UnreflectedD
public import DOZZ.Hypergeom.ODE.BranchOverlap
public import DOZZ.ShiftEquations.DualR.ReflectedShiftFull

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-!
# The first structure shift at real points, from the unreflected fusion formula

For `γ/2 < α₁ < 2/γ` and `α₁ + α₂ + α₃ > 2Q + γ/2`, the unreflected formula
(`DOZZ.gammaHalf_full_unreflected_formula`) and the diagonal classification
(`DOZZ.degenerateFourPoint_diagonal_classification`, at `χ = γ/2`) express the degenerate four-point
function on two bases; the coefficients of `|F₊|²` agree:
`-μ G(γ²/2, γα₁) C(α₁ + γ/2) = ρ(a, b, c) C(α₁ - γ/2)`, where `G` is the planar Gauss constant and
`ρ` the Gauss coefficient ratio. With `ρ l(-γ²/4) l(γα₁/2) l(2 + γ²/4 - γα₁/2) = 𝒜(α₁)` this is the
first structure shift `C(α₁ + γ/2) = -𝒜(α₁) C(α₁ - γ/2)/(πμ)` ([KRV, Theorem 9.1]).
-/

/-- `c = 1 - (γ/2)(Q - α₁) ∈ (0, 1)` for `γ/2 < α₁ < 2/γ`. -/
theorem gaussParameterC_half_mem_window {γ α₁ : ℝ} (hγ : 0 < γ)
    (h1 : γ / 2 < α₁) (h2 : α₁ < 2 / γ) :
    0 < gaussParameterC γ (γ / 2) α₁ ∧ gaussParameterC γ (γ / 2) α₁ < 1 := by
  unfold gaussParameterC
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hpos : 0 < γ / 2 * (Q γ - α₁) := mul_pos (by positivity) (by linarith)
  have hlt : γ / 2 * (Q γ - α₁) < γ / 2 * (Q γ - γ / 2) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hone : γ / 2 * (Q γ - γ / 2) = 1 := by
    rw [hQ]
    field_simp
    ring
  constructor <;> linarith

/-- **The first structure shift at real points**, from the unreflected formula. -/
theorem firstShift_real_of_unreflected {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hUnreflectedFormula : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
              ‖gaussFMinus H a b c z‖ ^ 2 +
            (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
              structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
                ‖gaussFPlus H a b c z‖ ^ 2)
    (h1 : γ / 2 < α₁) (h2 : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) :
    (structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ : ℂ) =
      -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) (α₁ : ℂ) (α₂ : ℂ) (α₃ : ℂ) *
        (structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ : ℂ) := by
  -- the three `l`-factors are real, finite and nonzero
  /- **The `|F₊|²` coefficients of the unreflected formula and the classification agree.** -/
  have unreflected_coefficient_real :
      (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ =
        gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ := by
    obtain ⟨H, hH⟩ := gauss_hypergeometric_exists
    have hQ : Q γ = 2 / γ + γ / 2 := rfl
    have hα₁Q : α₁ < Q γ := by linarith
    have hc := gaussParameterC_half_mem_window hγ h1 h2
    have hK := second_coefficient_of_classification P M hH γ μ (γ / 2) α₁ α₂ α₃ _
      (complex_ne_int_of_mem_unit hc.1 hc.2) (degenerateFourPoint_diagonal_classification hH P X M γ μ (γ / 2) α₁ α₂ α₃ hγ hγ2 hμ
        (Or.inl rfl) hα₁Q hα₂ hα₃ hs hX hM) (by
        intro z hz
        rw [← neg_div]
        exact hUnreflectedFormula hH z hz)
    rw [hK]
  set x₁ : ℝ := γ * α₁ / 2 with hx₁
  have hx₁0 : γ ^ 2 / 4 < x₁ := by
    rw [hx₁]
    nlinarith
  have hx₁1 : x₁ < 1 := by
    rw [hx₁]
    have : γ * α₁ < γ * (2 / γ) := mul_lt_mul_of_pos_left h2 hγ
    conv at this => rhs; equals 2 => field_simp
    linarith
  have hγsq : 0 < γ ^ 2 / 4 := by positivity
  have hγsq1 : γ ^ 2 / 4 < 1 := by nlinarith
  have hl₂ : lFun (-(γ ^ 2 / 4) : ℝ) ≠ 0 := lFun_ne_zero
    (ofReal_ne_neg_nat_of_mem (Or.inl ⟨by linarith, by linarith⟩))
    (by
      rw [show (1 : ℂ) - ((-(γ ^ 2 / 4) : ℝ) : ℂ) = ((1 + γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_ne_neg_nat_of_mem (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
  have hl₃ : lFun (2 + γ ^ 2 / 4 - x₁ : ℝ) ≠ 0 := lFun_ne_zero
    (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inr ⟨by linarith, by linarith⟩)))
    (by
      rw [show (1 : ℂ) - ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) = ((-(1 + γ ^ 2 / 4 - x₁)) : ℝ) by
        push_cast; ring]
      exact ofReal_ne_neg_nat_of_mem (Or.inl ⟨by linarith, by linarith⟩))
  -- the planar Gauss constant in terms of the three factors
  have hG : (planarGaussConstant (γ ^ 2 / 2) (γ * α₁) : ℂ) =
      (Real.pi : ℂ) / (lFun (x₁ : ℂ) * lFun ((-(γ ^ 2 / 4) : ℝ) : ℂ) *
        lFun ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ)) := by
    unfold planarGaussConstant
    rw [hx₁]
    congr 3 <;> push_cast <;> ring_nf
  -- the Gamma identity `ρ l l l = 𝒜`
  have hA := gaussCoefficientRatio_mul_eq_shiftCoeffA_half (α₂ := α₂) (α₃ := α₃) hγ
    (ne_of_lt (gaussParameterC_half_mem_window hγ h1 h2).2)
  conv at hA => lhs; rhs; equals lFun (x₁ : ℂ) * lFun ((-(γ ^ 2 / 4) : ℝ) : ℂ) * lFun ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) =>
    have e2 : ((γ / 2 : ℝ) : ℂ) * α₁ = x₁ := by rw [hx₁]; push_cast; ring
    have e3 : (2 : ℂ) + ((γ / 2 : ℝ) : ℂ) ^ 2 - ((γ / 2 : ℝ) : ℂ) * α₁ =
        ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) := by rw [hx₁]; push_cast; ring
    rw [show -((γ / 2 : ℝ) : ℂ) ^ 2 = ((-(γ ^ 2 / 4) : ℝ) : ℂ) by push_cast; ring, e3, e2]
    ring
  -- assemble
  have hKc := congrArg (fun r : ℝ => (r : ℂ)) (unreflected_coefficient_real)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hKc
  conv at hKc => lhs; lhs; rhs; equals planarGaussConstant (γ ^ 2 / 2) (γ * α₁) =>
    rw [hG, lFun_ofReal, lFun_ofReal, lFun_ofReal]
    norm_cast
  rw [hG] at hKc
  have hμc := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hπc := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  conv_rhs => lhs; rhs; equals shiftCoeffA γ ((γ / 2 : ℝ) : ℂ) α₁ α₂ α₃ => simp
  rw [← hA]
  have hL :=
    mul_ne_zero (mul_ne_zero (lFun_ne_zero
      (ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨by linarith, hx₁1⟩)))
      (by
        rw [show (1 : ℂ) - x₁ = ((1 - x₁ : ℝ) : ℂ) by push_cast; ring]
        exact ofReal_ne_neg_nat_of_mem (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))) hl₂) hl₃
  generalize lFun (x₁ : ℂ) * lFun ((-(γ ^ 2 / 4) : ℝ) : ℂ) * lFun ((2 + γ ^ 2 / 4 - x₁ : ℝ) : ℂ) = L
    at hL hKc ⊢
  generalize (gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
    (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) : ℂ) = ρ at hKc ⊢
  grind

/-!
# The first structure shift on a strip, from the unreflected formula

Fix spectators `α₂, α₃ ∈ (Q - η, Q)`. The continued slice `g(z) = C_f(z, α₂, α₃)`
(`DOZZ.unitVolumeStructureConstant_holomorphic_near_extended_domain`) is holomorphic near `(2η, Q)`
and equals the structure constant there. By the unreflected formula and the classification
(`firstShift_real_of_unreflected`) the first structure shift `C(x) = -𝒜(x - γ/2) C(x - γ)/(πμ)`
holds at every real `x ∈ (γ + 2η, Q)`. On a subinterval where `𝒜` has no zero or pole,
`g(x - γ) = m(x) g(x)` with the meromorphic multiplier `m = -πμ/𝒜(· - γ/2)`; the strip continuation
`exists_meromorphicOn_strip_of_shift` extends `g` to a meromorphic function on a strip with this
shift near every point, and the cut-off makes the first shift hold along the codiscrete filter of
`ℂ` ([KRV, §11]: "Therefore `F` extends to a meromorphic function on a strip").
-/

/-- **The first structure shift on a strip from the unreflected formula.** `hUnreflectedFormula` is the conclusion
of `DOZZ.gammaHalf_full_unreflected_formula` at the given field, chaos, coupling and cosmological
constant; the diagonal classification `DOZZ.degenerateFourPoint_diagonal_classification` is used
directly. -/
theorem structureConstant_first_shift_strip_of_unreflected
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hUnreflectedFormula : ∀ {H : ℂ → ℂ → ℂ → ℂ → ℂ}, IsGaussHypergeometricFamily H → ∀ α₁ α₂ α₃ : ℝ,
      γ / 2 < α₁ → α₁ < 2 / γ → α₂ < Q γ → α₃ < Q γ → 2 * Q γ + γ / 2 < α₁ + α₂ + α₃ →
      let a := gaussParameterA γ (γ / 2) α₁ α₂ α₃
      let b := gaussParameterB γ (γ / 2) α₁ α₂ α₃
      let c := gaussParameterC γ (γ / 2) α₁
      ∀ z ∈ gaussCutPlane,
        fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
              ‖gaussFMinus H a b c z‖ ^ 2 +
            (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
              structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
                ‖gaussFPlus H a b c z‖ ^ 2) :
    ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ →
        C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
            C (z - γ / 2) := by
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  obtain ⟨hη0, hηQ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- the continued slice and its window of holomorphy
  set ℓ : ℂ → Fin 3 → ℂ := tripleFirst α₂ α₃ with hℓ
  set g : ℂ → ℂ := fun z => structureConstantH f₃ γ μ (ℓ z) with hg
  set W : Set ℂ := ℓ ⁻¹' V₃ ∩ {z | 0 < (sExpC γ (ℓ z)).re} with hW
  have hsc : Continuous fun z => sExpC γ (ℓ z) := by
    exact ((((differentiable_pi.mp (differentiable_tripleFirst _ _) 0).continuous.add
      (differentiable_pi.mp (differentiable_tripleFirst _ _) 1).continuous).add
      (differentiable_pi.mp (differentiable_tripleFirst _ _) 2).continuous).sub
      continuous_const).div_const _
  have hWo : IsOpen W := (hV₃.preimage (differentiable_tripleFirst _ _).continuous).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hsc))
  have hgd : DifferentiableOn ℂ g W := fun z hz =>
    (analyticAt_structureConstantH_comp' hV₃ hf₃ hμ (differentiable_tripleFirst _ _) hz.1
      (analyticAt_Gamma_of_ne fun n hn => by
        have h : 0 < (sExpC γ (ℓ z)).re := hz.2
        rw [hn] at h
        simp at h
        linarith)).differentiableAt.differentiableWithinAt
  have hES : ∀ x : ℝ, 2 * η < x → x < Q γ → ExtendedSeiberg3 γ x α₂ α₃ := fun x h1 => extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηQ⟩ hα₂ hα₃ (by
      grind)
  have hWab : ∀ x : ℝ, 2 * η < x → x < Q γ → (x : ℂ) ∈ W := fun x h1 h2 => by
    refine ⟨?_, ?_⟩
    · show ℓ x ∈ V₃
      rw [hℓ, tripleFirst_ofReal]
      exact hV₃mem _ (hES x h1 h2)
    · show 0 < (sExpC γ (ℓ x)).re
      rw [hℓ, tripleFirst_ofReal, sExpC_complexify, Complex.ofReal_re]
      exact div_pos (by simp; linarith) hγ
  have hgv : ∀ x : ℝ, 2 * η < x → x < Q γ → g x = (structureConstant P M γ μ x α₂ α₃ : ℂ) :=
    fun x h1 h2 => by
      simp only [hg, hℓ, tripleFirst_ofReal]
      exact structureConstantH_complexify P M hμ _ (hf₃eq _ (hES x h1 h2))
  -- the shift coefficient and the multiplier
  set A : ℂ → ℂ := fun z => shiftCoeffA γ (γ / 2) z α₂ α₃ with hA
  have hAm : MeromorphicOn A univ := meromorphicOn_shiftCoeffA γ _ _ _
  have hAne : ∀ᶠ z in codiscrete ℂ, A z ≠ 0 :=
    eventually_shiftCoeffA_ne_zero γ _ _ (div_ne_zero hγc two_ne_zero)
      (lFun_ne_zero (fun n => by
        have h := ofReal_ne_neg_nat_of_mem (r := -(γ / 2) ^ 2) (Or.inl
          ⟨by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le], by
          linarith only [sq_pos_of_pos hγ]⟩) n
        intro hn
        apply h
        rw [← hn]
        push_cast
        ring) (fun n => by
        have h := ofReal_ne_neg_nat_of_mem (r := 1 + (γ / 2) ^ 2)
          (Or.inr (Or.inr ⟨by linarith only [sq_pos_of_pos hγ],
            by linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]⟩)) n
        intro hn
        apply h
        rw [← hn]
        push_cast
        ring))
  -- a window where `𝒜(· - γ/2)` is analytic and nonzero
  set x₀ : ℝ := (γ + 2 * η + Q γ) / 2 with hx₀
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u : ℝ, (AnalyticAt ℂ A (((x₀ + u : ℝ) : ℂ) - γ / 2) ∧
      A (((x₀ + u : ℝ) : ℂ) - γ / 2) ≠ 0) ∧ u ∈ Ioo (-((Q γ - γ - 2 * η) / 4))
        ((Q γ - γ - 2 * η) / 4) := by
    have e1 := eventually_ofReal_affine (x₀ := x₀ - γ / 2) (s := 1) one_ne_zero
      (hAm (((x₀ - γ / 2 : ℝ) : ℂ)) (mem_univ _)).eventually_analyticAt
    have e2 := eventually_ofReal_affine (p := fun z => A z ≠ 0) (x₀ := x₀ - γ / 2)
      one_ne_zero ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hAne) _)
    have hI : Ioo (-((Q γ - γ - 2 * η) / 4)) ((Q γ - γ - 2 * η) / 4) ∈ 𝓝 0 :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (nhdsWithin_le_nhds hI)).exists
    have e : (((x₀ - γ / 2 + u * 1 : ℝ) : ℂ)) = ((x₀ + u : ℝ) : ℂ) - γ / 2 := by
      push_cast; ring
    rw [e] at h1 h2
    grind
  set x₁ : ℝ := x₀ + u with hx₁
  have hx₁a : γ + 2 * η < x₁ := by linarith [hu3.1]
  have hx₁b : x₁ < Q γ := by linarith [hu3.2]
  have hloc : ∀ᶠ x : ℝ in 𝓝 x₁, AnalyticAt ℂ A (x - γ / 2) ∧ A (x - γ / 2) ≠ 0 := by
    have hc : ContinuousAt (fun x : ℝ => (x : ℂ) - γ / 2) x₁ := by fun_prop
    have h1 := eventually_analyticAt_comp hc hu1
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₁, A (x - γ / 2) ≠ 0 :=
      (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) - γ / 2) (x := x₁) hu1.continuousAt
        hc).eventually_ne hu2
    exact h1.and h2
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hloc
  set d₁ : ℝ := max (x₁ - δ / 2) (γ + 2 * η) with hd₁
  set d₂ : ℝ := min (x₁ + δ / 2) (Q γ) with hd₂
  have hd₁₂ : d₁ < d₂ := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith)
    (by linarith))
  have hd₁a : 2 * η + γ ≤ d₁ := by linarith [le_max_right (x₁ - δ / 2) (γ + 2 * η)]
  have hd₂b : d₂ ≤ Q γ := min_le_right _ _
  -- the multiplier and the real relation
  set m : ℂ → ℂ := fun z => -(Real.pi * μ) * (A (z - γ / 2))⁻¹ with hm
  have hmm : MeromorphicOn m univ := fun z _ =>
    (MeromorphicAt.const _ z).fun_mul ((hAm (z - γ / 2) (mem_univ _)).comp_analyticAt
      (g := fun w : ℂ => w - γ / 2) (by fun_prop)).inv
  have hm0 : ∃ z₀ : ℂ, AnalyticAt ℂ m z₀ ∧ m z₀ ≠ 0 := by
    refine ⟨x₁, ?_, ?_⟩
    · have ha : AnalyticAt ℂ (fun z => A (z - γ / 2)) x₁ :=
        AnalyticAt.comp_of_eq hu1 (by fun_prop) rfl
      fun_prop
    · simp only [hm]
      grind
  have hrel : ∀ x : ℝ, d₁ < x → x < d₂ → g (x - γ) = m x * g x := by
    intro x h1 h2
    have hxa : γ + 2 * η < x := lt_of_le_of_lt (le_max_right _ _) h1
    have hxb : x < Q γ := lt_of_lt_of_le h2 (min_le_right _ _)
    have hxδ : dist x x₁ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_left (x₁ - δ / 2) (γ + 2 * η)]
      · linarith [min_le_left (x₁ + δ / 2) (Q γ)]
    have hAx := (hδball hxδ).2
    have hl1 : γ / 2 < x - γ / 2 := by linarith
    have hl2 : x - γ / 2 < 2 / γ := by linarith
    have hls : 2 * Q γ + γ / 2 < x - γ / 2 + α₂ + α₃ := by linarith
    have hseed := firstShift_real_of_unreflected P X M (α₁ := x - γ / 2) (α₂ := α₂) (α₃ := α₃)
      hγ hγ2 hμ hX hM (fun hH => hUnreflectedFormula hH (x - γ / 2) α₂ α₃ hl1 hl2 hα₂.2 hα₃.2 hls) hl1 hl2
      hα₂.2 hα₃.2 hls
    conv at hseed => lhs; rhs; arg 5; ring
    rw [show x - γ / 2 - γ / 2 = x - γ by ring] at hseed
    conv at hseed => rhs; lhs; rhs; arg 3; equals (x : ℂ) - γ / 2 => push_cast; ring
    simp only [show (x : ℂ) - (γ : ℂ) = ((x - γ : ℝ) : ℂ) by push_cast; ring,
      hgv (x - γ) (by linarith) (by linarith), hgv x (by linarith) hxb, hm]
    change _ ≠ 0 at hAx
    rw [hseed]
    simp only [hA] at hAx ⊢
    generalize shiftCoeffA γ (γ / 2) (x - γ / 2) α₂ α₃ = a at hAx ⊢
    field_simp
  -- the strip continuation
  obtain ⟨h, hh, G, hGm, hGg, hGrel⟩ := exists_meromorphicOn_strip_of_shift
    hγ (by linarith) hd₁a hd₁₂ hd₂b hWo hWab hgd hmm hm0 hrel
  -- the first shift near every point of the strip
  have hrel' : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      G (z + ((γ / 2 : ℝ) : ℂ)) = (fun z => -(1 / (Real.pi * μ)) * A z) z *
        G (z + ((-(γ / 2) : ℝ) : ℂ)) := by
    intro w hw
    have hw' : w + (γ / 2 : ℝ) ∈ horizontalStrip h := add_ofReal_mem_horizontalStrip_glue hw _
    have h1 := ShiftGluing.eventually_comp_add _ (hGrel _ hw')
    have h2 := (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hAne) w
    filter_upwards [h1, h2] with z hz hAz
    have e2 : z + (γ / 2 : ℝ) - γ / 2 = z := by push_cast; ring
    conv at hz => lhs; rhs; equals z + ((-(γ / 2) : ℝ) : ℂ) => push_cast; ring
    simp only [hm, e2] at hz
    rw [hz]
    field_simp
  have hcut := cutoff_relation_codiscrete hh _ _ hrel'
  refine ⟨h / 2, half_pos hh, cutoffStrip (h / 2) G,
    meromorphicOn_cutoffStrip hGm (half_le_self hh.le), fun α h1 h2 => ?_, ?_⟩
  · rw [cutoffStrip_of_lt (by simp only [Complex.ofReal_im, abs_zero]; positivity), hGg α h1 h2]
    exact hgv α h1 h2
  · filter_upwards [hcut] with z hz
    simp only [hA] at hz
    convert hz using 2 <;> push_cast <;> ring_nf

/-!
# The first structure shift on a strip from the unreflected formula

`structureConstant_first_shift_strip_of_unreflected` with the proof of
`DOZZ.gammaHalf_full_unreflected_formula`: the conclusion of
`DOZZ.structureConstant_first_shift_strip`, with no remaining input. This is a helper with the exact
statement of `DOZZ.structureConstant_first_shift_strip`, not its proof.
-/

/-- **The first structure shift on a strip with no remaining input** (the exact statement of
`DOZZ.structureConstant_first_shift_strip`). -/
theorem structureConstant_first_shift_strip_unconditional
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) :
    ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ,
      MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ →
        C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ,
        C (z + γ / 2) =
          -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
            C (z - γ / 2) :=
  structureConstant_first_shift_strip_of_unreflected P X M γ μ η hγ hγ2 hμ hη hX hM α₂ α₃ hα₂ hα₃
    (fun hH α₁ a₂ a₃ h1 h2 h3 h4 hs =>
      gammaHalf_full_unreflected_formula hH P X M γ μ α₁ a₂ a₃ hγ hγ2 hμ h1 h2 h3 h4 hs hX hM)

end DOZZ.Proofs
