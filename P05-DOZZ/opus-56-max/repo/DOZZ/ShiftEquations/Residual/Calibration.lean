module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.DOZZAlgebra.FormulaShiftB
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.ShiftEquations.Residual.Slice
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
public import DOZZ.Roots.Normalization
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
import Mathlib.Analysis.Complex.CauchyIntegral
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw

@[expose] public noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace DOZZ.Proofs

/-- A complex power with fixed nonzero base tends to `1` as the exponent tends to `0`. -/
theorem zeroMode_tendsto_cpow {ι : Type*} {l : Filter ι} {a : ℂ} (ha : a ≠ 0) {s : ι → ℂ}
    (hs : Tendsto s l (𝓝 0)) : Tendsto (fun i => a ^ s i) l (𝓝 1) := by
  simpa [Function.comp_def] using  (continuousAt_const_cpow   ha).tendsto.comp hs

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} (P : Measure Ω) {U : ℂ → ℂ} {μ η : ℝ}
  (M : Ω → Measure ℂ) {t : ℝ} (hγ : 0 < γ) {α₂ : ℝ} (hγ2 : γ < 2) {α₃ : ℝ} (hU : IsUpsilon γ U)
  {t₀ : ℝ} (ht₀ : t₀ + α₂ + α₃ = 2 * Q γ) (hη : 0 < η ∧ Q γ - 2 * η > γ)
  (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ) (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)

/-- The slope limit along the shifted variable `w = (t - t₀) / 2`, as `t → t₀` with `t ≠ t₀`. -/
theorem zeroMode_tendsto_slope_comp (hU : Differentiable ℂ U) (h0 : U 0 = 0) :
    Tendsto (fun t  => U ((t - t₀) / 2 : ℝ) / ((t - t₀) / 2 : ℝ))
      (𝓝[≠] t₀) (𝓝 (deriv U 0)) := by
  refine (show Tendsto (fun x : ℝ => U (x : ℂ) / (x : ℂ)) (𝓝[≠] 0) _ by
      refine (show HasDerivAt .. by
          have h := (hU 0).hasDerivAt
          apply HasDerivAt.comp_ofReal <;> assumption).tendsto_slope_zero.congr fun x => ?_
      simp [h0, div_eq_inv_mul]).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h := (show Continuous  fun t  => (t - t₀) / 2  by fun_prop).tendsto t₀
    rw [sub_self, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    grind

include hγ hγ2 hU

/-- `Υ'(0) = Υ(γ / 2) ≠ 0`, since `γ / 2` lies in the open strip. -/
theorem zeroMode_deriv_ne_zero : deriv U 0 ≠ 0 := by
  rw [IsUpsilon.deriv_zero hγ hγ2 hU]
  have h2 : 0 < 2 / γ := by positivity
  simpa using  IsUpsilon.ne_zero_of_re hU (z := ((γ / 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (by rw [Complex.ofReal_re]; unfold Q; linarith)

include ht₀

/-- **The bracket of non-singular `Υ`-values tends to `1`.** At `t = t₀` (where
`t₀ + α₂ + α₃ = 2Q`) the half-sum is `Q`, so the denominator is `Υ(Q - t₀) Υ(Q - α₂) Υ(Q - α₃)
= Υ(t₀) Υ(α₂) Υ(α₃)` by reflection, which equals the (nonzero) numerator. -/
theorem zeroMode_bracket_limit (h₁ : 0 < t₀) (h₁' : t₀ < Q γ) (h₂ : 0 < α₂) (h₂' : α₂ < Q γ) (h₃ : 0 < α₃) (h₃' : α₃ < Q γ) :
    Tendsto (fun t : ℝ => U t * U α₂ * U α₃ /
        (U (((t : ℂ) + α₂ + α₃) / 2 - t) * U (((t : ℂ) + α₂ + α₃) / 2 - α₂) *
          U (((t : ℂ) + α₂ + α₃) / 2 - α₃))) (𝓝[≠] t₀) (𝓝 1) := by
  have hUc  := hU.1.continuous
  have hhalf : (t₀ + α₂ + α₃) / 2 = (Q γ : ℂ) := by
    have h :  (t₀ : ℂ) + α₂ + α₃  = ((t₀ + α₂ + α₃ : ℝ) : ℂ) := by simp
    simp_all
  have hN : Continuous  fun t : ℝ => U t * U α₂ * U α₃  := by fun_prop
  have hD : Continuous  fun t : ℝ => U (((t : ℂ) + α₂ + α₃) / 2 - t) *
      U (((t : ℂ) + α₂ + α₃) / 2 - α₂) * U (((t : ℂ) + α₂ + α₃) / 2 - α₃)  := by fun_prop
  have hDt₀ : U (((t₀ : ℂ) + α₂ + α₃) / 2 - t₀) * U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₂) *
      U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₃) = U t₀ * U α₂ * U α₃ := by
    rw [hhalf, IsUpsilon.reflect hγ hγ2 hU, IsUpsilon.reflect hγ hγ2 hU,
      IsUpsilon.reflect hγ hγ2 hU]
  have hne  :=
    mul_ne_zero (mul_ne_zero (IsUpsilon.ne_zero_of_re hU (z := t₀) h₁ h₁') (IsUpsilon.ne_zero_of_re hU (z := α₂) h₂ h₂'))
      (IsUpsilon.ne_zero_of_re hU (z := α₃) h₃ h₃')
  have hlim := (hN.tendsto t₀).div (hD.tendsto t₀) (by grind)
  rw [hDt₀, div_self hne] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

omit hγ2 hU

/-- **The product on the punctured neighbourhood.** For `t ≠ t₀` (so `s = sExp ≠ 0`),
`μ^s Γ(s)⁻¹ D(t, α₂, α₃)` factors as `(μ^s B^(-s)) Γ(s + 1)⁻¹ (2/γ) (Υ'(0) / q) · bracket`,
where `q = Υ(w) / w` with `w = (t - t₀) / 2`. -/
theorem zeroMode_formula_eq (ht : t ≠ t₀) :
     μ ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)  *
        dozzFormula γ μ U t α₂ α₃ =
       μ ^ (sExp γ t α₂ α₃ : ℂ) *
          (dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) ^ (-(sExp γ t α₂ α₃ : ℂ))  *
        (Complex.Gamma ( sExp γ t α₂ α₃  + 1))⁻¹ * (2 / γ) *
        (deriv U 0 / (U ((t - t₀) / 2 : ℝ) / ((t - t₀) / 2 : ℝ))) *
        (U t * U α₂ * U α₃ / (U ((t + α₂ + α₃) / 2 - t) *
          U ((t + α₂ + α₃) / 2 - α₂) * U ((t + α₂ + α₃) / 2 - α₃))) := by
  have hγc  := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hQ :  2 * (Q γ : ℂ)  = (t₀ : ℂ) + α₂ + α₃ := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) ht₀
    push_cast at h
    grind
  have hs : sExp γ t α₂ α₃ = (t - t₀) / γ := by
    unfold sExp
    grind
  have hsne : (sExp γ t α₂ α₃ : ℂ) ≠ 0 := by
    rw [hs]
    apply Complex.ofReal_ne_zero.mpr <;> grind
  have hexp : (2 * (Q γ : ℂ) - ((t : ℂ) + α₂ + α₃)) / (γ : ℂ) = -(sExp γ t α₂ α₃ : ℂ) := by
    rw [hs]
    push_cast
    grind
  have hw : ((t - t₀) / 2 : ℝ) = γ * (sExp γ t α₂ α₃ : ℂ) / 2 := by
    rw [hs]
    push_cast
    field_simp
  unfold dozzFormula
  grind

omit hγ ht₀

/-- The charge line `z ↦ (z, v, w)`. -/
def tripleFirst (v w : ℂ) (z : ℂ) : Fin 3 → ℂ := ![z, v, w]

theorem differentiable_tripleFirst {v w : ℂ} : Differentiable ℂ (tripleFirst v w) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_const _

theorem tripleFirst_ofReal (v w : ℝ) :
    tripleFirst v w t = complexifyNCharges ![t, v, w] := by
  funext i
  fin_cases i <;> simp [tripleFirst, complexifyNCharges]

/-- **The unit-volume structure constant at the zero mode** is `2/γ`. -/
theorem unitVolumeStructureConstant_zeroMode [IsProbabilityMeasure P] {α₁ : ℝ} (hs : sExp γ α₁ α₂ α₃ = 0) : unitVolumeStructureConstant P M γ α₁ α₂ α₃ = 2 / γ := by
  unfold unitVolumeStructureConstant
  simp_all

include hγ hγ2 hη hα₂ hα₃

/-- The slice `(t, α₂, α₃)` lies in the extended domain for `|α₂ - α₃| < t < Q`. -/
theorem extendedSeiberg3_slice (ht₁ : max (α₂ - α₃) (α₃ - α₂) < t) (ht₂ : t < Q γ) :
    ExtendedSeiberg3 γ t α₂ α₃ := by
  grind [Q, extendedSeiberg3_of_lt]

include hU

/-- **The calibrated slice identity.** If the structure constant is `c` times the DOZZ formula
near every point of `(2η, Q)` on the slice `(·, α₂, α₃)`, then the unit-volume structure constant
equals the normalized companion `μ^s Γ(s)⁻¹ D` at every point of that interval (and `c = 1`). -/
theorem slice_identity_calibrated {X : Ω → Distr} (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {c : ℂ} (hslice : ∀ x , 2 * η < x → x < Q γ → ∀ᶠ t  in 𝓝[≠] x,
       structureConstant P M γ μ t α₂ α₃  = c * dozzFormula γ μ U t α₂ α₃) :
    ∀ α₁ , 2 * η < α₁ → α₁ < Q γ →
       unitVolumeStructureConstant P M γ α₁ α₂ α₃  =
         μ ^ (sExp γ α₁ α₂ α₃ : ℂ) / Complex.Gamma (sExp γ α₁ α₂ α₃)  *
          dozzFormula γ μ U α₁ α₂ α₃ := by
  have  := hX.1
  obtain ⟨hη0, hηQ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
  set L₀ : ℝ := max (α₂ - α₃) (α₃ - α₂) with hL₀
  have hL₀η : L₀ < 2 * η := by
    grind
  have hES : ∀ t : ℝ, L₀ < t → t < Q γ → ExtendedSeiberg3 γ t α₂ α₃ := fun t h1 h2 =>
    extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηQ⟩ hα₂ hα₃ h1 h2
  set ℓ := tripleFirst α₂ (α₃ : ℂ) with hℓ
  set D₀ : Set ℂ := ℓ ⁻¹' V₃ with hD₀
  have hD₀mem : ∀ t : ℝ, L₀ < t → t < Q γ → (t : ℂ) ∈ D₀ := fun t h1 h2 => by
    change tripleFirst (α₂ : ℂ) (α₃ : ℂ) (t : ℂ) ∈ V₃
    rw [tripleFirst_ofReal]
    tauto
  set g : ℂ → ℂ := fun z => f₃ (ℓ z) with hg
  have hgval : ∀ t : ℝ, L₀ < t → t < Q γ →
      g t = (unitVolumeStructureConstant P M γ t α₂ α₃ : ℂ) := fun t h1 h2 => by
    change f₃ (tripleFirst (α₂ : ℂ) (α₃ : ℂ) (t : ℂ)) = _
    rw [tripleFirst_ofReal]
    exact hf₃eq ![t, α₂, α₃] (hES t h1 h2)
  have hgan : ∀ z ∈ D₀, AnalyticAt ℂ g z := fun z hz => (hf₃.comp (differentiable_tripleFirst).differentiableOn fun _ hz => hz).analyticAt ((hV₃.preimage (differentiable_tripleFirst).continuous).mem_nhds hz)
  -- the normalized companion along the same line
  set A : Fin 3 → ℂ → ℂ := ![fun z => z, fun _ => α₂, fun _ => α₃] with hA
  have hAd : ∀ i, Differentiable ℂ (A i) := by
    intro i
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const _
    · exact differentiable_const _
  set N : ℂ → ℂ := fun z => (μ ^ ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ) /
      Complex.Gamma ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ)) *
        dozzFormula γ μ U (A 0 z) (A 1 z) (A 2 z) with hN
  have hNval : ∀ t : ℝ, N t = ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) /
      Complex.Gamma (sExp γ t α₂ α₃)) * dozzFormula γ μ U t α₂ α₃ := fun t => by
    simp_all [sExp]
  -- agreement near a point of `(2η, Q)`
  set x₁ : ℝ := (2 * η + Q γ) / 2 with hx₁
  have hx₁1 : 2 * η < x₁ := by linarith
  have hx₁2 : x₁ < Q γ := by linarith
  set W := connectedComponentIn D₀ (x₁ : ℂ) with hW
  have hEq : ∀ w ∈ W, g =ᶠ[𝓝[≠] w] (fun z => c * N z) := fun w hw =>
    ShiftGluing.meromorphicOn_eventuallyEq_of_frequently (fun z hz => (hgan z (connectedComponentIn_subset D₀ _ hz)).meromorphicAt) (fun z _ =>
              (MeromorphicAt.const c z).mul (roots_formula_line_meromorphic hγ2 hγ hμ hU A hAd z (mem_univ z)))
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hD₀mem x₁ (by linarith) hx₁2)) hw
      ((tendsto_ofReal_nhdsNE x₁).frequently (show ∀ᶠ t : ℝ in 𝓝[≠] x₁, g t = c * N t by
      filter_upwards [hslice x₁ hx₁1 hx₁2, eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem (Ioo_mem_nhds hx₁1 hx₁2) fun t ht => ht)] with t ht hIt
      rw [hgval t (by linarith [hIt.1]) hIt.2, show (unitVolumeStructureConstant P M γ t α₂ α₃ : ℂ) = ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) * (structureConstant P M γ μ t α₂ α₃ : ℂ) by
          have hs : 0 < sExp γ t α₂ α₃ := (div_pos (by linarith [hα₂.1, hα₃.1, hIt.1]) hγ)
          have hΓ  := (Real.Gamma_pos_of_pos hs).ne'
          have hμs : μ ^ sExp γ t α₂ α₃ * μ ^ (-sExp γ t α₂ α₃) = 1 := by
            simp [← Real.rpow_add hμ]
          rw [show unitVolumeStructureConstant P M γ t α₂ α₃ =
              μ ^ sExp γ t α₂ α₃ / Real.Gamma (sExp γ t α₂ α₃) *
                structureConstant P M γ μ t α₂ α₃ by
              rw [residue_structureConstant_eq_unitVolume]
              grind, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hμ.le,
            Complex.Gamma_ofReal], ht, hNval]
      ring).frequently)
  have hIW : ∀ t : ℝ, L₀ < t → t < Q γ → (t : ℂ) ∈ W := by
    intro t h1 h2
    exact ((isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
             ⟨x₁, ⟨by linarith, hx₁2⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hD₀mem s hs.1 hs.2) : (fun s : ℝ => (s : ℂ)) '' Ioo L₀ (Q γ) ⊆ W) ⟨t, ⟨h1, h2⟩, rfl⟩
  -- calibration at the zero mode `s = 0`
  set t₀ : ℝ := 2 * Q γ - α₂ - α₃ with ht₀
  have ht₀1 : L₀ < t₀ := max_lt (by linarith [hα₃.2]) (by linarith [hα₂.2])
  have ht₀2 : t₀ < Q γ := by linarith [hα₂.1, hα₃.1]
  have hlim₁ : Tendsto (fun t : ℝ => g t) (𝓝[≠] t₀) (𝓝 ((2 / γ : ℝ) : ℂ)) := by
    have h : Tendsto (fun t : ℝ => g t) (𝓝[≠] t₀) (𝓝 (g t₀)) :=
      ((hgan (t₀ : ℂ) (hD₀mem t₀ ht₀1 ht₀2)).continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto t₀)).mono_left nhdsWithin_le_nhds
    grind [sExp, unitVolumeStructureConstant_zeroMode]
  have hlim₂ : Tendsto (fun t : ℝ => c * N t) (𝓝[≠] t₀) (𝓝 (c * (2 / γ))) := ((show Tendsto (fun t : ℝ => ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) * dozzFormula γ μ U t α₂ α₃) (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 (2 / γ)) by
      have ht₀ : (2 * Q γ - α₂ - α₃) + α₂ + α₃ = 2 * Q γ := (by ring)
      have hμc  := Complex.ofReal_ne_zero.mpr hμ.ne'
      have hBc : ((_ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos (by positivity) _)).ne'
      have hD := zeroMode_deriv_ne_zero hγ hγ2 hU
      have hs : Tendsto (fun t : ℝ => (sExp γ t α₂ α₃ : ℂ)) (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 0) := by
        have h0 : sExp γ (2 * Q γ - α₂ - α₃) α₂ α₃ = 0 := by
          unfold sExp
          grind
        have h := (show Continuous  fun t : ℝ => (sExp γ t α₂ α₃ : ℂ)  by
            unfold sExp
            fun_prop).tendsto (2 * Q γ - α₂ - α₃)
        rw [h0, Complex.ofReal_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hP : Tendsto (fun t : ℝ => (μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) *
          ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ (-(sExp γ t α₂ α₃ : ℂ)))
          (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 1) := by
        have h1 := zeroMode_tendsto_cpow hμc hs
        have h2 := zeroMode_tendsto_cpow hBc (by simpa using hs.neg)
        simpa using h1.mul h2
      have hmain := (((hP.mul (show Tendsto (fun i => (Complex.Gamma ((fun t => ↑(sExp γ t α₂ α₃)) i + 1))⁻¹) (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 1) by
          have h2 := Complex.continuousAt_Gamma_one.tendsto.comp (by simpa using hs.add_const 1)
          rw [Complex.Gamma_one] at h2
          simpa using h2.inv₀ one_ne_zero)).mul (tendsto_const_nhds (x :=  2 / (γ : ℂ) ))).mul
        ((tendsto_const_nhds (x := deriv U 0)).div (zeroMode_tendsto_slope_comp (t₀ := 2 * Q γ - α₂ - α₃) hU.1 (by
          rw [IsUpsilon.eq_zero_iff hγ hγ2 hU]
          exact ⟨0, 0, Or.inl (by simp)⟩)) hD)).mul (zeroMode_bracket_limit hγ hγ2 hU ht₀ (by linarith [hα₂.2, hα₃.2]) (by linarith [hα₂.1, hα₃.1]) (by linarith [hα₂.1]) hα₂.2 (by linarith [hα₃.1]) hα₃.2)
      rw [div_self hD] at hmain
      simp only [one_mul, mul_one] at hmain
      refine hmain.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (zeroMode_formula_eq hγ ht₀ ht).symm).const_mul c).congr fun t => by rw [hNval]
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, g t = c * N t :=
    (tendsto_ofReal_nhdsNE t₀).eventually (hEq _ (hIW t₀ ht₀1 ht₀2))
  have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
                    rw [sub_mul, one_mul, ← tendsto_nhds_unique (hlim₁.congr' hev) hlim₂]
                    push_cast
                    ring)).resolve_right (div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne')))
  -- pointwise identity on the slice
  intro α₁ h1 h2
  have hL₀α : L₀ < α₁ := by linarith
  have hs : 0 < sExp γ α₁ α₂ α₃ := by
    unfold sExp
    apply div_pos <;> grind
  have hcont₂ : ContinuousAt (fun z => c * N z) (α₁ : ℂ) :=
    (analyticAt_const.mul (roots_formula_line_analyticAt hγ2 hγ hμ hU A fun n hn => by
                              linarith (α₁ : ℂ) (fun i => (hAd i).analyticAt _) rfl rfl rfl (hES α₁ hL₀α h2))).continuousAt
  have hpt  :=
    tendsto_nhds_unique ((hgan _ (hD₀mem α₁ hL₀α h2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq _ (hIW α₁ hL₀α h2)).symm)
  grind

end DOZZ.Proofs
