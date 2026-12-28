module

public import RequestProject.Coercive
public import RequestProject.Reconstruction
public import RequestProject.ReconCompat
public import RequestProject.ReconTrace
public import RequestProject.ReconChordArc
public import RequestProject.Rellich
public import RequestProject.Divergence
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The resonance rank bound

Near an energy `E₀ > 0` the monodromy `U_E` of a bounded Lipschitz domain has at most
`dim ker(A_N - E₀)` eigenvalues close to `1` on the upper half circle
(`uniform_cayley_rank_bound`).  Along a sequence of counterexamples the waves `hw` are bounded in
`H¹(Ω)` by coercivity, and their closed transports `h = √2 ⟨e₀, W v⟩` converge to traces of Neumann
eigenfunctions (`exists_neumannEigenspace_same_trace`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real InnerProductSpace

noncomputable section
namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}

/-- The zero-conormal boundary transport `h = √2 ⟨e₀, W v⟩`. -/
def bdryTr (W : ℝ → Ell2 →L[ℂ] Ell2) (v : Ell2) (θ : ℝ) : ℂ := √2 * (W θ v : ℕ → ℂ) 0

/-- `κ = h - 2 hw v ∘ γ`. -/
def corr (E : ℝ) (γ : ℝ → ℂ) (W : ℝ → Ell2 →L[ℂ] Ell2) (v : Ell2) (θ : ℝ) : ℂ :=
  bdryTr W v θ - 2 * hw E γ v (γ θ)

/-- `W v = Y - W q` with `‖W q‖ ≤ ∫₀^θ ‖ε‖`. -/
lemma norm_holVec_sub_transport_le (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (v : Ell2)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : ‖holVec (isDirDensity_dens E γ v) √E (γ θ) - W θ v‖ ≤
      ∫ s in (0 : ℝ)..θ, ‖holErr √E (dens E γ v) γ s‖ := by
  have ha := isDirDensity_dens E γ v
  obtain ⟨hεm, D, hεD⟩ := holErr_bound (γ := γ) hK ha √E
  rw [holVec_transport hK hW ha hθ, holVec_dens, map_add, add_sub_cancel_left]
  refine ((W θ).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_le_one_of_mem_unitary (transport_mem_unitary hK hW hθ))).trans
    (intervalIntegral.norm_integral_le_of_norm_le hθ.1 (Eventually.of_forall fun s hs => ?_)
      (intervalIntegrable_of_bounded hεm.norm (fun s => (norm_norm _).trans_le (hεD s)) _ _)))
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact norm_le_one_of_mem_unitary (transport_mem_unitary hK hW ⟨hs.1.le, hs.2.trans hθ.2⟩)

lemma norm_corr_le (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (v : Ell2)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ‖corr E γ W v θ‖ ≤ √2 * ∫ s in (0 : ℝ)..θ, ‖holErr √E (dens E γ v) γ s‖ := by
  have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
  have h : corr E γ W v θ = -(√2 *
      ((holVec (isDirDensity_dens E γ v) √E (γ θ) - W θ v : Ell2) : ℕ → ℂ) 0) := by
    rw [lp.coeFn_sub, Pi.sub_apply, holVec_zero, corr, bdryTr, hw_apply]
    linear_combination herglotzCoeff √E (dens E γ v) 0 (γ θ) * h2
  rw [h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm two_ne_zero _ 0).trans
    (norm_holVec_sub_transport_le hK hW v hθ)) (Real.sqrt_nonneg 2)

/-- The derivative of `κ`. -/
def corrD (E : ℝ) (γ : ℝ → ℂ) (W : ℝ → Ell2 →L[ℂ] Ell2) (v : Ell2) (s : ℝ) : ℂ :=
  -(Complex.I * √E) * (deriv γ s * ((W s v : ℕ → ℂ) 1 - herglotzCoeff √E (dens E γ v) 1 (γ s)) -
    conj (deriv γ s) * herglotzCoeff √E (dens E γ v) (-1) (γ s))

lemma corr_eq_integral (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (v : Ell2)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : IntervalIntegrable (corrD E γ W v) volume 0 θ ∧
      corr E γ W v θ = ∫ s in (0 : ℝ)..θ, corrD E γ W v s := by
  have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
  have ha := dens_ii E γ v
  have h0 : (v : ℕ → ℂ) 0 = √2 * hw E γ v (γ 0) := by
    conv_lhs => rw [← holVec_dens E γ v]
    exact holVec_zero _ _ _
  have h1 := transport_coord_eq hK hW v 0 hθ
  have h3 := herglotzCoeff_comp_eq ha √E 0 hK θ
  have hi1 := (transport_coord_intervalIntegrable hK hW v 0).mono_set
    (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by positivity)]; exact hθ))
  have hc := fun m => (continuous_herglotzCoeff ha √E m).comp hK.continuous
  have hd : IntervalIntegrable (deriv γ) volume 0 θ := intervalIntegrable_of_bounded
    (measurable_deriv γ).aestronglyMeasurable (fun s => norm_deriv_le_of_lipschitz hK) _ _
  have hd' : IntervalIntegrable (fun s => conj (deriv γ s)) volume 0 θ :=
    intervalIntegrable_of_bounded (Complex.continuous_conj.measurable.comp
      (measurable_deriv γ)).aestronglyMeasurable
      (fun s => (Complex.norm_conj _).trans_le (norm_deriv_le_of_lipschitz hK)) _ _
  have hi2 : IntervalIntegrable (fun s => -(Complex.I * √E / 2) * (deriv γ s *
      herglotzCoeff √E (dens E γ v) (0 + 1) (γ s) + conj (deriv γ s) *
        herglotzCoeff √E (dens E γ v) (0 - 1) (γ s))) volume 0 θ :=
    ((hd.mul_continuousOn (hc _).continuousOn).add
      (hd'.mul_continuousOn (hc _).continuousOn)).const_mul _
  rw [corr, bdryTr, h1, h0, hw_apply, h3]
  have e : ∀ s, √2 * (transportCoeff γ E s (W s v) : ℕ → ℂ) 0 - 2 * (-(Complex.I * √E / 2) *
      (deriv γ s * herglotzCoeff √E (dens E γ v) (0 + 1) (γ s) + conj (deriv γ s) *
        herglotzCoeff √E (dens E γ v) (0 - 1) (γ s))) = corrD E γ W v s := fun s => by
    simp only [corrD, transportCoeff_apply_coord, shiftN_apply_zero, shiftWeight, ite_true, zero_add,
      zero_sub]
    linear_combination -(Complex.I * √E / 2) * deriv γ s * (W s v : ℕ → ℂ) 1 * h2
  refine ⟨((hi1.const_mul _).sub (hi2.const_mul _)).congr fun s _ => e s, ?_⟩
  simp only [← e]
  have e1 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := θ) (√2 : ℂ)
    fun s => (transportCoeff γ E s (W s v) : ℕ → ℂ) 0
  have e2 := intervalIntegral.integral_const_mul (μ := volume) (a := 0) (b := θ) (2 : ℂ)
    fun s => -(Complex.I * √E / 2) * (deriv γ s * herglotzCoeff √E (dens E γ v) (0 + 1) (γ s) +
      conj (deriv γ s) * herglotzCoeff √E (dens E γ v) (0 - 1) (γ s))
  rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _), e1, e2]
  linear_combination herglotzCoeff √E (dens E γ v) 0 (γ 0) * h2

/-- `κ` is Lipschitz on `[0, 2π]` with constant controlled by `∮ |hw v ∘ γ|`. -/
lemma norm_corr_sub_le {E₁ : ℝ} (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (hE₁ : E ≤ E₁)
    (v : Ell2) {θ θ' : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hθ' : θ' ∈ Icc 0 (2 * π)) :
    ‖corr E γ W v θ - corr E γ W v θ'‖ ≤ √E₁ * K * (√E₁ * (K / 2 * (√2 * √E₁ * K * (2 * π) + 1)) +
      √E₁ * K) * (∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖) * |θ - θ'| := by
  obtain ⟨hi, h1⟩ := corr_eq_integral hK hW v hθ
  obtain ⟨hi', h1'⟩ := corr_eq_integral hK hW v hθ'
  rw [h1, h1', intervalIntegral.integral_interval_sub_left hi hi', ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have hs' : s ∈ Icc 0 (2 * π) := (uIoc_subset_uIcc.trans ((convex_Icc 0 (2 * π)).ordConnected.uIcc_subset
    hθ' hθ)) hs
  set I := ∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖
  have hE : √E ≤ √E₁ := Real.sqrt_le_sqrt hE₁
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by positivity) fun s _ => norm_nonneg _
  obtain ⟨hεm, D, hεD⟩ := holErr_bound (γ := γ) hK (isDirDensity_dens E γ v) √E
  have hB : ‖(W s v : ℕ → ℂ) 1 - herglotzCoeff √E (dens E γ v) 1 (γ s)‖ ≤
      √E₁ * (K / 2 * (√2 * √E₁ * K * (2 * π) + 1)) * I := by
    rw [← holVec_one (isDirDensity_dens E γ v), norm_sub_rev, ← Pi.sub_apply, ← lp.coeFn_sub]
    refine (lp.norm_apply_le_norm two_ne_zero _ 1).trans ((norm_holVec_sub_transport_le hK hW v hs').trans
      (((intervalIntegral.integral_mono_interval le_rfl hs'.1 hs'.2 (Eventually.of_forall fun s =>
        norm_nonneg _) (intervalIntegrable_of_bounded hεm.norm (fun s => (norm_norm _).trans_le (hεD s))
          _ _)).trans (integral_holErr_le hK hE₁ v ⟨by positivity, le_rfl⟩)).trans ?_))
    gcongr
  have hF : ‖herglotzCoeff √E (dens E γ v) (-1) (γ s)‖ ≤ √E₁ * K * I :=
    (norm_neg_one_coeff_le hK (isDirDensity_dens E γ v) √E (herglotzCoeff_dens_neg E γ v) hs').trans (by
      rw [abs_of_nonneg (Real.sqrt_nonneg E)]; gcongr; rfl)
  have hd := norm_deriv_le_of_lipschitz hK (x₀ := s)
  rw [corrD, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg E), mul_assoc √E₁, mul_assoc √E₁]
  refine mul_le_mul hE ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc _ ≤ K * (√E₁ * (K / 2 * (√2 * √E₁ * K * (2 * π) + 1)) * I) + K * (√E₁ * K * I) := by gcongr
    _ = _ := by ring

lemma continuousOn_bdryTr (hW : IsTransport γ E W) (v : Ell2) :
    ContinuousOn (bdryTr W v) (Icc 0 (2 * π)) := by
  have h : ContinuousOn (fun θ => ⟪basisVec 0, W θ v⟫_ℂ) (Icc 0 (2 * π)) :=
    continuousOn_const.inner (hW.1.clm_apply continuousOn_const)
  simp only [basisVec, inner_single] at h
  exact continuousOn_const.mul h

/-- Grönwall: the wave is controlled on the boundary by its closed transport. -/
lemma integral_hw_le_bdryTr (hK : LipschitzWith K γ) (E₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ E, E ≤ E₁ → ∀ W,
    IsTransport γ E W → ∀ v : Ell2, ∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖ ≤
      C * ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr W v s‖ := by
  set C₁ := K / 2 * (√2 * √E₁ * K * (2 * π) + 1)
  set c := √2 * (√E₁ * C₁) / 2 + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨Real.exp (c * (2 * π)), (Real.exp_pos _).le, fun E hE₁ W hW v => ?_⟩
  have hu : Continuous fun s => ‖hw E γ v (γ s)‖ :=
    ((contDiff_hw E γ v).continuous.comp hK.continuous).norm
  have hh := (continuousOn_bdryTr hW v).norm
  set ρ : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, ‖hw E γ v (γ s)‖ with hρ
  set H := ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr W v s‖
  have hH : 0 ≤ H := intervalIntegral.integral_nonneg (by positivity) fun s _ => norm_nonneg _
  have hρc : Continuous ρ := intervalIntegral.continuous_primitive (fun a b => hu.intervalIntegrable a b) 0
  have hρ0 : ∀ θ, 0 ≤ θ → 0 ≤ ρ θ := fun θ hθ => intervalIntegral.integral_nonneg hθ fun s _ => norm_nonneg _
  have hpt : ∀ s ∈ Icc 0 (2 * π), ‖hw E γ v (γ s)‖ ≤ 1 / 2 * ‖bdryTr W v s‖ + c * ρ s := fun s hs => by
    have h1 := norm_corr_le hK hW v hs
    have h2 : ∫ s in (0 : ℝ)..s, ‖holErr √E (dens E γ v) γ s‖ ≤ √E₁ * C₁ * ρ s :=
      (integral_holErr_le hK hE₁ v hs).trans (by
        have := hρ0 s hs.1
        have : √E ≤ √E₁ := Real.sqrt_le_sqrt hE₁
        gcongr)
    have h3 : ‖2 * hw E γ v (γ s)‖ ≤ ‖bdryTr W v s‖ + ‖corr E γ W v s‖ := by
      rw [show 2 * hw E γ v (γ s) = bdryTr W v s - corr E γ W v s by rw [corr]; ring]
      exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_ofNat] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
    have := hρ0 s hs.1
    rw [hc]
    linarith
  have hint : ∀ θ ∈ Icc 0 (2 * π), ρ θ ≤ c * (∫ s in (0 : ℝ)..θ, ρ s) + H / 2 := fun θ hθ => by
    have hi : IntervalIntegrable (fun s => ‖bdryTr W v s‖) volume 0 θ :=
      (hh.mono (by rw [uIcc_of_le hθ.1]; exact Icc_subset_Icc le_rfl hθ.2)).intervalIntegrable
    refine (intervalIntegral.integral_mono_on hθ.1 (hu.intervalIntegrable _ _) ((hi.const_mul _).add
      ((hρc.intervalIntegrable _ _).const_mul _)) fun s hs => hpt s ⟨hs.1, hs.2.trans hθ.2⟩).trans ?_
    rw [intervalIntegral.integral_add (hi.const_mul _) ((hρc.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2 (Eventually.of_forall fun s =>
      norm_nonneg (bdryTr W v s)) (hh.intervalIntegrable_of_Icc (by positivity) : IntervalIntegrable _ volume _ _)
    linarith
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun θ => ∫ s in (0 : ℝ)..θ, ρ s)
    (f' := ρ) (δ := 0) (K := c) (ε := H / 2) (a := 0) (b := 2 * π)
    (intervalIntegral.continuous_primitive (fun a b => hρc.intervalIntegrable a b) 0).continuousOn
    (fun x _ => (intervalIntegral.integral_hasDerivAt_right (hρc.intervalIntegrable _ _)
      hρc.aestronglyMeasurable.stronglyMeasurableAtFilter hρc.continuousAt).hasDerivWithinAt)
    (by simp) (fun x hx => by
      rw [Real.norm_of_nonneg (hρ0 x hx.1), Real.norm_of_nonneg (intervalIntegral.integral_nonneg hx.1
        fun s hs => hρ0 s hs.1)]
      exact hint x ⟨hx.1, hx.2.le⟩) (2 * π) ⟨by positivity, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hc0.ne'] at hG
  simp only [zero_mul, zero_add, sub_zero] at hG
  have h1 := hint _ ⟨by positivity, le_rfl⟩
  have h2 := mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hG) hc0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc0.ne'] at h2
  have h3 : 0 ≤ Real.exp (c * (2 * π)) * H := by positivity
  linarith

lemma norm_nrm_le (hK : LipschitzWith K γ) (i : Fin 2) (θ : ℝ) : ‖nrm γ i θ‖ ≤ K := by
  rw [nrm, Complex.norm_real]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj,
    show ‖coordDir i‖ = 1 by fin_cases i <;> simp [coordDir], one_mul]
  exact norm_deriv_le_of_lipschitz hK

lemma measurable_nrm (γ : ℝ → ℂ) (i : Fin 2) : Measurable (nrm γ i) :=
  Complex.measurable_ofReal.comp (Complex.measurable_re.comp
    ((((measurable_deriv γ).const_mul _).neg).const_mul _))

/-- `|∫_Ω ∂ᵢ(G ψ)| ≤ C K ∮ |G|` for bounded `ψ`. -/
lemma norm_integral_fderiv_mul_le (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hK : LipschitzWith K γ) {G ψ : ℂ → ℂ} {KG Kψ : NNReal} {CG Cψ : ℝ}
    (hG : LipschitzWith KG G) (hψ : LipschitzWith Kψ ψ) (hCG : ∀ z, ‖G z‖ ≤ CG)
    (hCψ : ∀ z, ‖ψ z‖ ≤ Cψ) (i : Fin 2) :
    ‖∫ z in Ω, fderiv ℝ (fun z => G z * ψ z) z (coordDir i)‖ ≤
      Cψ * K * ∫ θ in (0 : ℝ)..(2 * π), ‖G (γ θ)‖ := by
  obtain ⟨L, hL'⟩ := lipschitzWith_mul_of_bounded hG hψ hCG hCψ
  have hC0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  rw [integral_fderiv_coordDir hb hL hγ hL' (C := CG * Cψ) (fun z => (norm_mul_le _ _).trans
    (mul_le_mul (hCG z) (hCψ z) (norm_nonneg _) ((norm_nonneg _).trans (hCG z)))) i]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
    fun θ _ => ?_) (((hG.continuous.comp hK.continuous).norm.intervalIntegrable 0 (2 * π)).const_mul
      (Cψ * K))).trans_eq (intervalIntegral.integral_const_mul _ _)
  rw [norm_mul, norm_mul, mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hCψ _) (norm_nrm_le hK i θ) (norm_nonneg _) hC0)
    (norm_nonneg _)

lemma lap_eq_wirtinger {χ : ℂ → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (z : ℂ) :
    fderiv ℝ (fun z => dirD χ 1 z - Complex.I * dirD χ Complex.I z) z 1 +
      Complex.I * fderiv ℝ (fun z => dirD χ 1 z - Complex.I * dirD χ Complex.I z) z Complex.I =
        lap χ z := by
  have hd : Differentiable ℝ (fderiv ℝ χ) :=
    (hχ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h1 : ∀ v w, dirD (dirD χ v) w z = fderiv ℝ (fderiv ℝ χ) z w v := fun v w => by
    have : HasFDerivAt (dirD χ v) ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ χ) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z (hd z).hasFDerivAt
    rw [dirD, this.fderiv]
    rfl
  have h2 : ∀ v, DifferentiableAt ℝ (dirD χ v) z := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z (hd z).hasFDerivAt).differentiableAt
  have hs := (hχ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) 1 Complex.I
  have h3 : ∀ w, fderiv ℝ (fun z => dirD χ 1 z - Complex.I * dirD χ Complex.I z) z w =
      dirD (dirD χ 1) w z - Complex.I * dirD (dirD χ Complex.I) w z := fun w => by
    rw [fderiv_fun_sub (h2 1) ((h2 _).const_mul _), fderiv_const_mul (h2 _)]
    rfl
  rw [h3, h3, lap, h1, h1, h1, h1, hs]
  linear_combination -(fderiv ℝ (fderiv ℝ χ) z Complex.I Complex.I) * Complex.I_sq

/-- `∫_Ω u (Δχ + E χ)` for a wave `u` is a boundary term without derivatives of `u`. -/
lemma norm_integral_hw_helm_le (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hK : LipschitzWith K γ) {χ : ℂ → ℂ} (hχ : TestFunction univ χ)
    (E₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ E₁ → ∀ v : Ell2,
      ‖∫ z in Ω, hw E γ v z * (lap χ z + E * χ z)‖ ≤
        C * ∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖ := by
  set ψ : ℂ → ℂ := fun z => dirD χ 1 z - Complex.I * dirD χ Complex.I z with hψdef
  have hψ : TestFunction univ ψ := by
    have := (hχ.dirD 1).add ((hχ.dirD Complex.I).const_mul (-Complex.I))
    simpa only [ψ, neg_mul, ← sub_eq_add_neg] using this
  have hnice : ∀ {f : ℂ → ℂ}, TestFunction univ f → (∃ K' : NNReal, LipschitzWith K' f) ∧
      ∃ C, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C := fun hf => by
    obtain ⟨C, hC⟩ := hf.2.1.exists_bound_of_continuous hf.1.continuous
    exact ⟨ContDiff.lipschitzWith_of_hasCompactSupport hf.2.1 hf.1 (by simp), C,
      (norm_nonneg _).trans (hC 0), hC⟩
  obtain ⟨⟨Kψ, hKψ⟩, Cψ, hCψ0, hCψ⟩ := hnice hψ
  obtain ⟨⟨Kχ, hKχ⟩, Cχ, hCχ0, hCχ⟩ := hnice hχ
  refine ⟨2 * (Cψ * K) + √E₁ * (2 * (Cχ * K)) * (√E₁ * K * (2 * π)), by positivity,
    fun E hE hE₁ v => ?_⟩
  have ha := dens_ii E γ v
  set F := fun m => herglotzCoeff √E (dens E γ v) m with hF
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖dens E γ v φ‖
  have hFb : ∀ m z, ‖F m z‖ ≤ A := fun m z => norm_herglotzCoeff_le _ m z
  have hFL := fun m => lipschitzWith_herglotzCoeff ha √E m
  choose KF hKF using hFL
  have hFd : ∀ m, Differentiable ℝ (F m) := fun m => differentiable_herglotzCoeff ha √E m
  have hFD : ∀ m z w, fderiv ℝ (F m) z w = -(Complex.I * √E / 2) * (w * F (m + 1) z +
      conj w * F (m - 1) z) := fun m z w => fderiv_herglotzCoeff_apply ha √E m z w
  have hint : ∀ m {f : ℂ → ℂ} {Kf : NNReal} {Cf : ℝ}, LipschitzWith Kf f → (∀ z, ‖f z‖ ≤ Cf) → ∀ w,
      IntegrableOn (fun z => fderiv ℝ (fun z => F m z * f z) z w) Ω := fun m f Kf Cf hf hCf w => by
    obtain ⟨L, hL'⟩ := lipschitzWith_mul_of_bounded (hKF m) hf (hFb m) hCf
    exact Measure.integrableOn_of_bounded hb.measure_lt_top.ne (measurable_fderiv_apply_const ℝ _
      w).aestronglyMeasurable (Eventually.of_forall fun z =>
        (fderiv ℝ _ z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hL') w)
  have hE2 : (√E : ℂ) * √E = E := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hE.le]
  have key : ∫ z in Ω, hw E γ v z * (lap χ z + E * χ z) =
      ((∫ z in Ω, fderiv ℝ (fun z => F 0 z * ψ z) z (coordDir 0)) +
        Complex.I * ∫ z in Ω, fderiv ℝ (fun z => F 0 z * ψ z) z (coordDir 1)) +
      Complex.I * √E * ((∫ z in Ω, fderiv ℝ (fun z => F (-1) z * χ z) z (coordDir 0)) -
        Complex.I * ∫ z in Ω, fderiv ℝ (fun z => F (-1) z * χ z) z (coordDir 1)) := by
    have i1 := hint 0 hKψ hCψ
    have i2 := hint (-1) hKχ hCχ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i2 _) ((i2 _).const_mul _),
      ← integral_add (i1 _) ((i1 _).const_mul _), ← integral_const_mul]
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_add
      ((i1 _).add ((i1 _).const_mul Complex.I)) (((i2 _).sub ((i2 _).const_mul Complex.I)).const_mul _))
    have hψd := hψ.1.differentiable (by simp) z
    have hχd := hχ.1.differentiable (by simp) z
    simp only [fderiv_fun_mul (hFd _ z) hψd, fderiv_fun_mul (hFd _ z) hχd, add_apply, smul_apply,
      smul_eq_mul, hFD, show coordDir 0 = 1 from rfl, show coordDir 1 = Complex.I from rfl]
    rw [← lap_eq_wirtinger hχ.1 z]
    simp only [hw_apply, map_one, Complex.conj_I, zero_add, zero_sub, neg_add_cancel, ← hψdef]
    simp only [ψ, dirD, F]
    linear_combination ((Complex.I * √E / 2) * (fderiv ℝ χ z 1 - Complex.I * fderiv ℝ χ z Complex.I) *
      (F 1 z - F (-1) z) + √E ^ 2 * χ z * F 0 z - Complex.I ^ 2 * √E ^ 2 / 2 * χ z *
        (F 0 z - F (-1 - 1) z)) * Complex.I_sq - χ z * F 0 z * hE2
  have hb0 := fun i => norm_integral_fderiv_mul_le hb hL hγ hK (hKF 0) hKψ (hFb 0) hCψ i
  have hb1 := fun i => norm_integral_fderiv_mul_le hb hL hγ hK (hKF (-1)) hKχ (hFb (-1)) hCχ i
  set I₀ := ∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖ with hI₀
  have hI0 : 0 ≤ I₀ := intervalIntegral.integral_nonneg (by positivity) fun s _ => norm_nonneg _
  have hE' : √E ≤ √E₁ := Real.sqrt_le_sqrt hE₁
  have h1 : ∫ s in (0 : ℝ)..(2 * π), ‖F (-1) (γ s)‖ ≤ √E₁ * K * (2 * π) * I₀ := by
    refine (intervalIntegral.integral_mono_on (by positivity) (((hKF (-1)).continuous.comp
      hK.continuous).norm.intervalIntegrable _ _) intervalIntegrable_const fun s hs =>
        (norm_neg_one_coeff_le hK (isDirDensity_dens E γ v) √E (herglotzCoeff_dens_neg E γ v) hs)).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg (Real.sqrt_nonneg E)]
    change 2 * π * (√E * K * I₀) ≤ _
    have : √E * K * I₀ ≤ √E₁ * K * I₀ := by gcongr
    nlinarith [Real.pi_pos]
  have hb1' := fun i => (hb1 i).trans (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cχ * K))
  rw [key]
  have hI : ∀ x : ℂ, ‖Complex.I * x‖ = ‖x‖ := fun x => by rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add (hb0 0)
    ((hI _).trans_le (hb0 1)))) ?_).trans (b := _ + √E₁ * (2 * (Cχ * K * (√E₁ * K * (2 * π) * I₀)))) ?_)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg E)]
    refine mul_le_mul hE' ((norm_sub_le _ _).trans ((add_le_add (hb1' 0) ((hI _).trans_le
      (hb1' 1))).trans_eq (two_mul _).symm)) (norm_nonneg _) (Real.sqrt_nonneg _)
  · change Cψ * K * I₀ + Cψ * K * I₀ + _ ≤ _
    linarith

lemma eq_zero_of_helm (hΩ : MeasurableSet Ω) (hE : 0 < E) {u : L2 Ω} (h : ∀ χ, TestFunction univ χ →
    ∫ z in Ω, u z * (lap χ z + E * χ z) = 0) : u = 0 := by
  have h1 := ae_eq_zero_of_helmholtz hE isOpen_univ isConnected_univ (R := 0) (fun _ _ => mem_univ _)
    (memLp_extZero hΩ u) fun φ hφ => (integral_extZero_mul hΩ u _).trans (h φ hφ)
  rw [Measure.restrict_univ] at h1
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hΩ] with z h2 h3
  simpa [extZero, h3] using h2

lemma integral_toLp_mul {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) (g : ℂ → ℂ) :
    ∫ z in Ω, hf.toLp f z * g z = ∫ z in Ω, f z * g z :=
  integral_congr_ae (hf.coeFn_toLp.mono fun z hz => congrArg (· * g z) hz)

/-- If the closed transports tend to zero on the boundary, the waves tend to zero in `Ω`. -/
lemma hw_limit_eq_zero (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {E₀ : ℝ} (hE₀ : 0 < E₀) {E : ℕ → ℝ} (hE : ∀ n, 0 < E n)
    (hEt : Tendsto E atTop (𝓝 E₀)) {W : ℕ → ℝ → Ell2 →L[ℂ] Ell2}
    (hW : ∀ n, IsTransport γ (E n) (W n)) {v : ℕ → Ell2}
    (hh : Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr (W n) (v n) s‖) atTop (𝓝 0)) {u : L2 Ω}
    (hu : Tendsto (fun n => hwL hb (E n) γ (v n)) atTop (𝓝 u)) : u = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨E₁, hE₁⟩ := hEt.bddAbove_range
  have hE₁' : ∀ n, E n ≤ E₁ := fun n => hE₁ (mem_range_self n)
  refine eq_zero_of_helm hL.1.1.measurableSet hE₀ fun χ hχ => ?_
  obtain ⟨C, hC, hC'⟩ := norm_integral_hw_helm_le hb hL hγ hK hχ E₁
  obtain ⟨D, hD, hD'⟩ := integral_hw_le_bdryTr hK E₁
  have h1 : Tendsto (fun n => ∫ z in Ω, hw (E n) γ (v n) z * (lap χ z + E n * χ z)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hC' (E n) (hE n) (hE₁' n) (v n)).trans (mul_le_mul_of_nonneg_left
      (hD' (E n) (hE₁' n) (W n) (hW n) (v n)) hC)) (by simpa using (hh.const_mul D).const_mul C)
  have hi : ∀ (U : L2 Ω) {f : ℂ → ℂ}, TestFunction univ f →
      Integrable (fun z => U z * f z) (volume.restrict Ω) := fun U f hf =>
    integrable_mul_test (Lp.memLp U) hf
  have hs : ∀ (U : L2 Ω) (E : ℝ), ∫ z in Ω, U z * (lap χ z + E * χ z) =
      (∫ z in Ω, U z * lap χ z) + E * ∫ z in Ω, U z * χ z := fun U E => by
    rw [← integral_const_mul, ← integral_add (hi U hχ.lap) ((hi U hχ).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have ht : ∀ {f : ℂ → ℂ}, TestFunction univ f → Tendsto (fun n => ∫ z in Ω,
      hwL hb (E n) γ (v n) z * f z) atTop (𝓝 (∫ z in Ω, u z * f z)) := fun hf =>
    tendsto_integral_mul (hf.conj.memLp' 2) hu
  refine tendsto_nhds_unique ?_ h1
  rw [hs]
  refine ((ht hχ.lap).add (((Complex.continuous_ofReal.tendsto _).comp hEt).mul (ht hχ))).congr
    fun n => ?_
  rw [Function.comp_apply, ← hs]
  exact integral_toLp_mul (memLp_hw hb _ _ _) _

/-! ### Compactness -/

lemma inner_toLp_conj {ψ : ℂ → ℂ} (hψ : MemLp (fun z => conj (ψ z)) 2 (volume.restrict Ω)) (X : L2 Ω) :
    ⟪hψ.toLp _, X⟫_ℂ = ∫ z in Ω, X z * ψ z := by
  rw [L2.inner_def]
  exact integral_congr_ae (hψ.coeFn_toLp.mono fun z hz => by
    simp only [RCLike.inner_apply, hz, Complex.conj_conj])

/-- `L¹` convergence of traces against uniformly convergent bounded weights. -/
lemma tendsto_integral_mul_bdry {f w : ℕ → ℝ → ℂ} {h w₀ : ℝ → ℂ} {C : ℝ} {δ : ℕ → ℝ}
    (hf : ∀ n, IntervalIntegrable (f n) volume 0 (2 * π)) (hh : IntervalIntegrable h volume 0 (2 * π))
    (hw : ∀ n, AEStronglyMeasurable (w n) volume) (hw₀ : AEStronglyMeasurable w₀ volume)
    (hC : ∀ n, ∀ s ∈ Icc 0 (2 * π), ‖w n s‖ ≤ C) (hδ : ∀ n, ∀ s ∈ Icc 0 (2 * π), ‖w n s - w₀ s‖ ≤ δ n)
    (hC₀ : ∀ s ∈ Icc 0 (2 * π), ‖w₀ s‖ ≤ C) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hfh : Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), ‖f n s - h s‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), f n s * w n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..(2 * π), h s * w₀ s)) := by
  have hm : ∀ {g w : ℝ → ℂ}, IntervalIntegrable g volume 0 (2 * π) → AEStronglyMeasurable w volume →
      (∀ s ∈ Icc 0 (2 * π), ‖w s‖ ≤ C) → IntervalIntegrable (fun s => g s * w s) volume 0 (2 * π) :=
    fun hg hw hC => by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)] at hg ⊢
      exact hg.mul_bdd hw.restrict ((ae_restrict_mem measurableSet_Icc).mono hC)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (g := fun n =>
    (∫ s in (0 : ℝ)..(2 * π), ‖f n s - h s‖) * C + (∫ s in (0 : ℝ)..(2 * π), ‖h s‖) * δ n)
    (by simpa using (hfh.mul_const C).add (hδ0.const_mul _))
  rw [← intervalIntegral.integral_sub (hm (hf n) (hw n) (hC n)) (hm hh hw₀ hC₀),
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (((hf n).sub hh).norm.mul_const _) (hh.norm.mul_const _)]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
    fun s hs => ?_) ((((hf n).sub hh).norm.mul_const _).add (hh.norm.mul_const _))
  rw [show f n s * w n s - h s * w₀ s = (f n s - h s) * w n s + h s * (w n s - w₀ s) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC n s (Ioc_subset_Icc_self hs)) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hδ n s (Ioc_subset_Icc_self hs)) (norm_nonneg _)

section Lip
variable {f : ℂ → ℂ} {Kf : NNReal} {C : ℝ}

lemma memLp_lip_grad (hb : Bornology.IsBounded Ω) (hf : LipschitzWith Kf f) (i : Fin 2) :
    MemLp (fun z => fderiv ℝ f z (coordDir i)) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  exact MemLp.of_bound (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable _
    (Eventually.of_forall fun z => (fderiv ℝ f z).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hf) _)

lemma integral_gradSq_eq (hb : Bornology.IsBounded Ω) (hf : LipschitzWith Kf f) :
    ∫ z in Ω, gradSq f z = ∑ i, ‖(memLp_lip_grad hb hf i).toLp _‖ ^ 2 := by
  have h := fun i => (memLp_lip_grad hb hf i).integrable_norm_pow two_ne_zero
  simp only [norm_sq_toLp, Fin.sum_univ_two]
  exact integral_add (h 0) (h 1)

/-- Integration by parts against a test function on `ℂ`. -/
lemma integral_by_parts (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hf : LipschitzWith Kf f) (hC : ∀ z, ‖f z‖ ≤ C) {χ : ℂ → ℂ}
    (hχ : TestFunction univ χ) (i : Fin 2) : (∫ z in Ω, f z * fderiv ℝ χ z (coordDir i)) +
      ∫ z in Ω, fderiv ℝ f z (coordDir i) * χ z =
        ∫ θ in (0 : ℝ)..(2 * π), f (γ θ) * (χ (γ θ) * nrm γ i θ) := by
  obtain ⟨Kχ, hKχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχ.2.1 hχ.1 (by simp)
  obtain ⟨Cχ, hCχ⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  obtain ⟨L, hL'⟩ := lipschitzWith_mul_of_bounded hf hKχ hC hCχ
  have h := integral_fderiv_coordDir hb hL hγ hL' (C := C * Cχ) (fun z => (norm_mul_le _ _).trans
    (mul_le_mul (hC z) (hCχ z) (norm_nonneg _) ((norm_nonneg _).trans (hC z)))) i
  simp only [mul_assoc] at h
  rw [← h]
  refine (integral_add ((memLp_of_continuous_bounded hb hf.continuous hC).integrable_mul
    ((hχ.dirD _).memLp' 2)) ((memLp_lip_grad hb hf i).integrable_mul (hχ.memLp' 2))).symm.trans
      (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt] with z hz
  rw [fderiv_fun_mul hz (hχ.1.differentiable (by simp) z)]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, dirD]
  ring

end Lip

lemma sq_integral_norm_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℂ} (hF : MemLp F 2 μ) : (∫ x, ‖F x‖ ∂μ) ^ 2 ≤ μ.real univ * ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have h1 := (hF.integrable one_le_two).norm
  have h2 := hF.integrable_norm_pow two_ne_zero
  set I := ∫ x, ‖F x‖ ∂μ
  set m := μ.real univ
  rcases (measureReal_nonneg : 0 ≤ m).eq_or_lt with hm | hm
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 hm.symm)
    simp [I, this]
  have h : 0 ≤ ∫ x, (m * ‖F x‖ - I) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (m * ‖F x‖ - I) ^ 2 = m ^ 2 * ‖F x‖ ^ 2 - 2 * m * I * ‖F x‖ + I ^ 2 := fun x => by ring
  simp only [e] at h
  rw [integral_add (f := fun x => m ^ 2 * ‖F x‖ ^ 2 - 2 * m * I * ‖F x‖) ((h2.const_mul _).sub
    (h1.const_mul _)) (integrable_const _), integral_sub (h2.const_mul _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at h
  have : 0 ≤ m * (m * (∫ x, ‖F x‖ ^ 2 ∂μ) - I ^ 2) := by linear_combination h
  linarith [(mul_nonneg_iff_of_pos_left hm).1 this]

lemma tendsto_zero_of_sq_le {ι : Type*} {l : Filter ι} {x d : ι → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hd : Tendsto d l (𝓝 0)) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ η > 0, ∀ i, x i ^ 2 ≤ A * ((1 + 1 / η) * d i ^ 2 + η * B)) : Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε ^ 2 / (2 * (A * B + 1))
  have hη : 0 < η := by positivity
  have h1 : Tendsto (fun i => A * ((1 + 1 / η) * d i ^ 2)) l (𝓝 0) := by
    simpa using ((hd.pow 2).const_mul (1 + 1 / η)).const_mul A
  filter_upwards [h1.eventually_lt_const (show 0 < ε ^ 2 / 2 by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx i)]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ((h η hη i).trans_lt ?_)
  have h2 : A * (η * B) ≤ ε ^ 2 / 2 := by
    rw [show A * (η * B) = ε ^ 2 / 2 * (A * B / (A * B + 1)) by simp only [η]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- Compactness for Lipschitz functions bounded in `H¹(Ω)`: strong limits in `L²(Ω)` and on the
boundary, weak limits of the gradients. -/
lemma exists_lip_limit (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {f : ℕ → ℂ → ℂ} {Kf : ℕ → NNReal} {C : ℕ → ℝ}
    (hf : ∀ n, LipschitzWith (Kf n) (f n)) (hC : ∀ n z, ‖f n z‖ ≤ C n) {M : ℝ}
    (hM : ∀ n, ∫ z in Ω, ‖f n z‖ ^ 2 ≤ M ^ 2) (hM' : ∀ n, ∫ z in Ω, gradSq (f n) z ≤ M ^ 2)
    (hM0 : 0 ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (V : L2 Ω) (g : Fin 2 → L2 Ω), IsWeakGradient Ω V g ∧
      (∀ ψ : ℂ → ℂ, MemLp (fun z => conj (ψ z)) 2 (volume.restrict Ω) →
        Tendsto (fun n => ∫ z in Ω, f (φ n) z * ψ z) atTop (𝓝 (∫ z in Ω, V z * ψ z)) ∧
        ∀ i, Tendsto (fun n => ∫ z in Ω, fderiv ℝ (f (φ n)) z (coordDir i) * ψ z) atTop
          (𝓝 (∫ z in Ω, g i z * ψ z))) ∧
      ∃ h : ℝ → ℂ, IntervalIntegrable h volume 0 (2 * π) ∧
        Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), ‖f (φ n) (γ s) - h s‖) atTop (𝓝 0) := by
  have hm := fun n => memLp_of_continuous_bounded hb (hf n).continuous (hC n)
  set U : ℕ → L2 Ω := fun n => (hm n).toLp (f n)
  set G : ℕ → Fin 2 → L2 Ω := fun n i => (memLp_lip_grad hb (hf n) i).toLp _
  have hwg : ∀ n, IsWeakGradient Ω (U n) (G n) := fun n χ hχ i => by
    rw [integral_toLp_mul (hm n), integral_toLp_mul (memLp_lip_grad hb (hf n) i),
      ← add_eq_zero_iff_eq_neg, integral_by_parts hb hL hγ (hf n) (hC n) hχ.univ' i]
    refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
    have : χ (γ θ) = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
      have h1 := boundaryParam_mem_frontier hγ θ
      rw [frontier, hL.1.1.interior_eq] at h1
      exact h1.2 (hχ.2.2 h')
    simp [this]
  have hUM : ∀ n, ‖U n‖ ≤ M := fun n => abs_le_of_sq_le_sq' ((norm_sq_toLp (hm n)).trans_le (hM n)) hM0 |>.2
  have hGM : ∀ n i, ‖G n i‖ ≤ M := fun n i => (abs_le_of_sq_le_sq' ((Finset.single_le_sum
    (f := fun i => ‖G n i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((integral_gradSq_eq hb (hf n)).symm.trans_le (hM' n))) hM0).2
  obtain ⟨φ₁, hφ₁, V, hV⟩ := rellich_compact hb hL U G hwg M hUM hGM
  obtain ⟨φ₂, hφ₂, g₀, hg₀⟩ := exists_weak_subseq (fun n => G (φ₁ n) 0) M fun n => hGM _ _
  obtain ⟨φ₃, hφ₃, g₁, hg₁⟩ := exists_weak_subseq (fun n => G (φ₁ (φ₂ n)) 1) M fun n => hGM _ _
  have hV' : Tendsto (fun n => U (φ₁ (φ₂ (φ₃ n)))) atTop (𝓝 V) :=
    hV.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hg' : ∀ i z, Tendsto (fun n => ⟪z, G (φ₁ (φ₂ (φ₃ n))) i⟫_ℂ) atTop (𝓝 ⟪z, ![g₀, g₁] i⟫_ℂ) :=
    fun i z => by
      fin_cases i
      · exact (hg₀ z).comp hφ₃.tendsto_atTop
      · exact hg₁ z
  have hlim : ∀ ψ : ℂ → ℂ, MemLp (fun z => conj (ψ z)) 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, f (φ₁ (φ₂ (φ₃ n))) z * ψ z) atTop (𝓝 (∫ z in Ω, V z * ψ z)) ∧
      ∀ i, Tendsto (fun n => ∫ z in Ω, fderiv ℝ (f (φ₁ (φ₂ (φ₃ n)))) z (coordDir i) * ψ z) atTop
        (𝓝 (∫ z in Ω, ![g₀, g₁] i z * ψ z)) := fun ψ hψ => by
    refine ⟨(tendsto_integral_mul hψ hV').congr fun n => integral_toLp_mul (hm _) _, fun i => ?_⟩
    have h := hg' i (hψ.toLp _)
    simp only [inner_toLp_conj] at h
    exact h.congr fun n => integral_toLp_mul (memLp_lip_grad hb (hf _) i) _
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), V, ![g₀, g₁], fun χ hχ i => ?_, hlim, ?_⟩
  · refine tendsto_nhds_unique (tendsto_integral_mul ((hχ.dirD _).conj.memLp' 2) hV') ?_
    refine (((hlim χ (hχ.conj.memLp' 2)).2 i).neg).congr fun n => ?_
    rw [← integral_toLp_mul (memLp_lip_grad hb (hf _) i)]
    exact (hwg _ χ hχ i).symm
  -- strong convergence of the traces
  · obtain ⟨CT, hCT, hT⟩ := trace_sq_le hb hL hγ
    obtain ⟨K, hK⟩ := hγ.lipschitz
    set φ := φ₁ ∘ φ₂ ∘ φ₃
    set μ := volume.restrict (Ioc (0 : ℝ) (2 * π)) with hμ
    have hmB : ∀ n, MemLp (fun s => f (φ n) (γ s)) 2 μ := fun n =>
      MemLp.of_bound ((hf _).continuous.comp hK.continuous).aestronglyMeasurable (C (φ n))
        (Eventually.of_forall fun s => hC _ _)
    have h2 : ∀ {F : ℝ → ℂ} (hF : MemLp F 2 μ), ‖hF.toLp F‖ ^ 2 = ∫ s in (0 : ℝ)..(2 * π), ‖F s‖ ^ 2 :=
      fun hF => by rw [intervalIntegral.integral_of_le (by positivity), norm_sq_toLp]
    have hc : CauchySeq fun n => (hmB n).toLp _ := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      refine tendsto_zero_of_sq_le hCT (B := 4 * M ^ 2) (by positivity)
        (cauchySeq_iff_tendsto_dist_atTop_0.1 hV'.cauchySeq) (fun _ => dist_nonneg) fun η hη p => ?_
      have hd := (hf (φ p.1)).sub (hf (φ p.2))
      have hdC : ∀ z, ‖f (φ p.1) z - f (φ p.2) z‖ ≤ C (φ p.1) + C (φ p.2) := fun z =>
        (norm_sub_le _ _).trans (add_le_add (hC _ z) (hC _ z))
      have h3 := hT η hη _ _ hd _ hdC
      rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub, h2, norm_sq_toLp]
      refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ?_ hη.le)) hCT)
      have h4 : ∀ i, (memLp_lip_grad hb hd i).toLp _ = G (φ p.1) i - G (φ p.2) i := fun i => by
        rw [← MemLp.toLp_sub]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae (hf (φ p.1)).ae_differentiableAt,
          ae_restrict_of_ae (hf (φ p.2)).ae_differentiableAt] with z h1 h2
        rw [show (fun x => f (φ p.1) x - f (φ p.2) x) = f (φ p.1) - f (φ p.2) from rfl,
          fderiv_sub h1 h2]
        rfl
      have h5 := fun n => (integral_gradSq_eq hb (hf n)).symm.trans_le (hM' n)
      refine (integral_gradSq_eq hb hd).trans_le ?_
      simp only [h4]
      have h6 : ∀ a b : L2 Ω, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
        nlinarith [norm_sub_le a b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]
      refine (Finset.sum_le_sum fun i _ => h6 _ _).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [h5 (φ p.1), h5 (φ p.2)]
    obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hc
    have hHi : IntervalIntegrable H volume 0 (2 * π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 ((Lp.memLp H).integrable one_le_two)
    refine ⟨H, hHi, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at hH
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (by positivity) fun s _ =>
      norm_nonneg _) (fun n => ?_) (by have := hH.const_mul √(2 * π); rwa [mul_zero] at this)
    have h4 := sq_integral_norm_le_of_memLp ((hmB n).sub (Lp.memLp H))
    have h5 : ‖(hmB n).toLp _ - H‖ ^ 2 = ∫ s, ‖f (φ n) (γ s) - H s‖ ^ 2 ∂μ := by
      conv_lhs => rw [← Lp.toLp_coeFn H (Lp.memLp H), ← MemLp.toLp_sub, norm_sq_toLp]
      rfl
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine abs_le_of_sq_le_sq' (h4.trans_eq ?_) (by positivity) |>.2
    have h6 : μ.real univ = 2 * π := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity), h5, h6]
    rfl

lemma norm_endpoint_sub_le (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (v : Ell2) :
    ‖W (2 * π) v - v‖ ≤ ‖monodromy W v - v‖ := by
  have hu := transport_mem_unitary hK hW (θ := 2 * π) ⟨by positivity, le_rfl⟩
  have : W (2 * π) v - v = -(W (2 * π) (monodromy W v - v)) := by
    rw [map_sub, monodromy, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.comp_apply,
      show (W (2 * π)).comp (star (W (2 * π))) = 1 from Unitary.mul_star_self_of_mem hu,
      one_apply_eq_self, neg_sub]
  rw [this, norm_neg]
  exact ((W (2 * π)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_le_one_of_mem_unitary hu))

/-- The closed transport is orthogonal to Herglotz conormals up to `‖(U - 1) v‖`. -/
lemma norm_integral_bdryTr_mul_le (hK : LipschitzWith K γ) (hclosed : γ (2 * π) = γ 0)
    (hW : IsTransport γ E W) (v : Ell2) {a : ℝ → ℂ} (ha : IsDirDensity a) :
    ‖∫ s in (0 : ℝ)..(2 * π), bdryTr W v s * conj (herglotzConormal √E a γ s)‖ ≤
      2 * ‖herglotzVec ha √E (γ 0)‖ * ‖monodromy W v - v‖ := by
  obtain ⟨hgm, B, hgB⟩ := herglotzConormal_bounded ha.intervalIntegrable √E hK
  have h1 := inner_observationAdj hW.1 hgm hgB v
  have hu := transport_mem_unitary hK hW (θ := 2 * π) ⟨by positivity, le_rfl⟩
  have h2 : ∀ s, bdryTr W v s * conj (herglotzConormal √E a γ s) =
      √2 * (conj (herglotzConormal √E a γ s) * observation W v s) := fun s => by
    rw [bdryTr, observation, basisVec, inner_single]; ring
  have hO := (driven_endpoint hK hW hgm hgB (((continuous_herglotzVec ha √E).comp
    hK.continuous).continuousOn) (fun θ _ => herglotz_driven ha hK E θ)
      (congrArg (herglotzVec ha √E) hclosed)).2
  have h3 : ⟪observationAdj W (herglotzConormal √E a γ), v⟫_ℂ = conj (√2 * Complex.I) *
      ⟪herglotzVec ha √E (γ 0), W (2 * π) v - v⟫_ℂ := by
    rw [hO, inner_smul_left, sub_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
    rfl
  have h4 := norm_endpoint_sub_le hK hW v
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, ← h1, h3, norm_mul, norm_mul, Complex.norm_conj, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    ← mul_assoc, Real.mul_self_sqrt two_pos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))) two_pos.le

/-- Herglotz conormals depend continuously on the wave number, uniformly on the boundary. -/
lemma norm_herglotzConormal_sub_le (hK : LipschitzWith K γ) {a : ℝ → ℂ} (ha : IsDirDensity a) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ k k' : ℝ, |k| ≤ R → |k'| ≤ R → ∀ s ∈ Icc 0 (2 * π),
      ‖herglotzConormal k a γ s - herglotzConormal k' a γ s‖ ≤ C * |k - k'| ∧
        ‖herglotzConormal k a γ s‖ ≤ C := by
  have hai := ha.intervalIntegrable
  obtain ⟨Rγ, hRγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK.continuous.continuousOn (s := Icc 0 (2 * π)))
  have hRγ0 : 0 ≤ Rγ := (norm_nonneg _).trans (hRγ 0 ⟨le_rfl, by positivity⟩)
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖ with hAdef
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
    fun _ _ => norm_nonneg _)
  have hA := fun k m z => norm_herglotzCoeff_le (a := a) k m z
  have hF : ∀ k k' m z, ‖herglotzCoeff k a m z - herglotzCoeff k' a m z‖ ≤ |k - k'| * ‖z‖ * A :=
    fun k k' m z => by
      have hp : ∀ φ, ‖planeWave k z φ - planeWave k' z φ‖ ≤ |k - k'| * ‖z‖ := fun φ => by
        have h1 : ∀ k : ℝ, planeWave k z φ = planeWave 1 (k * z) φ := fun k => by
          rw [planeWave, planeWave, mul_assoc (k : ℂ) z, Complex.re_ofReal_mul]
          push_cast; ring_nf
        have h2 := norm_planeWave_sub_le 1 (k * z) (k' * z) φ
        rwa [← h1, ← h1, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, abs_one, one_mul,
          Real.norm_eq_abs] at h2
      unfold herglotzCoeff
      rw [← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_herglotz hai k m z)
        (intervalIntegrable_herglotz hai k' m z), norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.two_pi_pos, hAdef, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
        fun φ _ => ?_) (hai.norm.const_mul _)
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, show ‖Complex.exp (-((m : ℂ) * φ * Complex.I))‖ = 1 by
        rw [show -((m : ℂ) * φ * Complex.I) = ((-(m * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hp φ) (norm_nonneg _)
  refine ⟨K * A * (1 + |R| * Rγ) + |R| * (K * A), by positivity, fun k k' hk hk' s hs => ?_⟩
  have hd := norm_deriv_le_of_lipschitz hK (x₀ := s)
  have hkR := hk.trans (le_abs_self R)
  have hk'R := hk'.trans (le_abs_self R)
  set X := fun k : ℝ => conj (deriv γ s) * herglotzCoeff k a (-1) (γ s) -
    deriv γ s * herglotzCoeff k a 1 (γ s)
  have hX : ∀ k, herglotzConormal k a γ s = (k / 2 : ℝ) * X k := fun k => by
    rw [herglotzConormal_eq hai]; push_cast; rfl
  have hX1 : ∀ k, ‖X k‖ ≤ 2 * (K * A) := fun k => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, two_mul]
    exact add_le_add (mul_le_mul hd (hA _ _ _) (norm_nonneg _) K.2) (mul_le_mul hd (hA _ _ _) (norm_nonneg _) K.2)
  have hX2 : ‖X k - X k'‖ ≤ 2 * (K * (|k - k'| * Rγ * A)) := by
    rw [show X k - X k' = conj (deriv γ s) * (herglotzCoeff k a (-1) (γ s) - herglotzCoeff k' a (-1) (γ s)) -
      deriv γ s * (herglotzCoeff k a 1 (γ s) - herglotzCoeff k' a 1 (γ s)) by simp only [X]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, two_mul]
    have h : ∀ m, ‖herglotzCoeff k a m (γ s) - herglotzCoeff k' a m (γ s)‖ ≤ |k - k'| * Rγ * A := fun m =>
      (hF k k' m _).trans (by gcongr; exact hRγ s hs)
    exact add_le_add (mul_le_mul hd (h _) (norm_nonneg _) K.2) (mul_le_mul hd (h _) (norm_nonneg _) K.2)
  constructor
  · rw [hX, hX, show ((k / 2 : ℝ) : ℂ) * X k - (k' / 2 : ℝ) * X k' =
      ((k - k') / 2 : ℝ) * X k + (k' / 2 : ℝ) * (X k - X k') by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_div, abs_two]
    have h1 := mul_le_mul_of_nonneg_left (hX1 k) (by positivity : 0 ≤ |k - k'| / 2)
    have h2 := mul_le_mul (div_le_div_of_nonneg_right hk'R two_pos.le) hX2 (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ |R| * (K * A) * |k - k'| := by positivity
    linarith
  · rw [hX, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have h1 := mul_le_mul (div_le_div_of_nonneg_right hkR two_pos.le) (hX1 k) (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ K * A * (1 + |R| * Rγ) := by positivity
    linarith

/-- The wave has bounded boundary integral. -/
lemma exists_integral_hw_bdry_le (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (M : ℝ) : ∃ I₁, 0 ≤ I₁ ∧ ∀ E (v : Ell2),
      ∫ z in Ω, ‖hw E γ v z‖ ^ 2 ≤ M ^ 2 → ∫ z in Ω, gradSq (hw E γ v) z ≤ M ^ 2 →
        ∫ s in (0 : ℝ)..(2 * π), ‖hw E γ v (γ s)‖ ≤ I₁ := by
  obtain ⟨CT, hCT, hT⟩ := trace_sq_le hb hL hγ
  obtain ⟨K, hK⟩ := hγ.lipschitz
  refine ⟨√(2 * π * (CT * (3 * M ^ 2))), Real.sqrt_nonneg _, fun E v h1 h2 => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨L, hL'⟩ := lipschitzWith_herglotzCoeff (dens_ii E γ v) √E 0
  have h3 := hT 1 one_pos _ L hL' _ (norm_herglotzCoeff_le √E 0)
  have h4 := sq_integral_norm_le_of_memLp (μ := volume.restrict (Ioc 0 (2 * π)))
    (F := fun s => hw E γ v (γ s)) (MemLp.of_bound (((contDiff_hw E γ v).continuous.comp
      hK.continuous).aestronglyMeasurable) _ (Eventually.of_forall fun s => norm_herglotzCoeff_le √E 0 _))
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (by positivity)] at h4
  rw [intervalIntegral.integral_of_le (by positivity)] at h3 ⊢
  refine h4.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left ?_ hCT)) (by positivity))
  change (1 + 1 / 1) * (∫ z in Ω, ‖hw E γ v z‖ ^ 2) + 1 * (∫ z in Ω, gradSq (hw E γ v) z) ≤ _
  linarith

lemma nice_ePlane (ξ v : ℂ) : ∃ (K' : NNReal) (C' : ℝ), LipschitzWith K' (dirD (ePlane ξ) v) ∧
    ∀ z, ‖dirD (ePlane ξ) v z‖ ≤ C' := by
  rw [dirD_ePlane]
  set c : ℂ := -(2 * π * Complex.I) * (conj v * ξ).re
  refine ⟨⟨‖c‖ * (2 * π * ‖ξ‖), by positivity⟩, ‖c‖, LipschitzWith.of_dist_le_mul fun z w => ?_,
    fun z => by rw [norm_mul, norm_ePlane, mul_one]⟩
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, ePlane_comm ξ z, ePlane_comm ξ w]
  exact (mul_le_mul_of_nonneg_left (norm_ePlane_sub_le z w ξ) (norm_nonneg c)).trans_eq
    (mul_assoc _ _ _).symm

/-- Limits of closed transports of bounded waves are traces of Neumann eigenfunctions. -/
lemma exists_eigen_limit (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {E₀ : ℝ} (hE₀ : 0 < E₀) {E : ℕ → ℝ}
    (hEt : Tendsto E atTop (𝓝 E₀)) {W : ℕ → ℝ → Ell2 →L[ℂ] Ell2}
    (hW : ∀ n, IsTransport γ (E n) (W n)) {v : ℕ → Ell2} {M : ℝ}
    (hM : ∀ n, ∫ z in Ω, ‖hw (E n) γ (v n) z‖ ^ 2 ≤ M ^ 2)
    (hM' : ∀ n, ∫ z in Ω, gradSq (hw (E n) γ (v n)) z ≤ M ^ 2)
    (hU : Tendsto (fun n => ‖monodromy (W n) (v n) - v n‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ℂ, IntervalIntegrable h volume 0 (2 * π) ∧
      Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr (W (φ n)) (v (φ n)) s - h s‖) atTop (𝓝 0) ∧
      ∃ p ∈ neumannEigenspace Ω E₀, ∃ gp, IsWeakGradient Ω p gp ∧ ∀ χ, TestFunction univ χ → ∀ i,
        ∫ s in (0 : ℝ)..(2 * π), h s * (χ (γ s) * nrm γ i s) =
          (∫ z in Ω, p z * fderiv ℝ χ z (coordDir i)) + ∫ z in Ω, gp i z * χ z := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨E₁, hE₁⟩ := hEt.bddAbove_range
  have hE₁' : ∀ n, E n ≤ E₁ := fun n => hE₁ (mem_range_self n)
  obtain ⟨I₁, hI₁, hI⟩ := exists_integral_hw_bdry_le hb hL hγ M
  -- the Lipschitz correction
  set c₃ := √E₁ * K * (√E₁ * (K / 2 * (√2 * √E₁ * K * (2 * π) + 1)) + √E₁ * K)
  have hc₃ : 0 ≤ c₃ := by positivity
  set κ := fun n => corr (E n) γ (W n) (v n)
  have hκL : ∀ n, ∀ θ ∈ Icc 0 (2 * π), ∀ θ' ∈ Icc 0 (2 * π), ‖κ n θ - κ n θ'‖ ≤ c₃ * I₁ * |θ - θ'| :=
    fun n θ hθ θ' hθ' => (norm_corr_sub_le hK (hW n) (hE₁' n) (v n) hθ hθ').trans (by
      gcongr; exact hI _ _ (hM n) (hM' n))
  have hκ0 : ∀ n, κ n 0 = 0 := fun n => by
    rw [show κ n 0 = _ from (corr_eq_integral hK (hW n) (v n) ⟨le_rfl, by positivity⟩).2,
      intervalIntegral.integral_same]
  have hκ2 : Tendsto (fun n => ‖κ n (2 * π)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hU.const_mul √2)
    have h0 : (v n : ℕ → ℂ) 0 = √2 * hw (E n) γ (v n) (γ 0) := by
      conv_lhs => rw [← holVec_dens (E n) γ (v n)]
      exact holVec_zero _ _ _
    have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
    have : κ n (2 * π) = √2 * ((W n (2 * π) (v n) - v n : Ell2) : ℕ → ℂ) 0 := by
      rw [lp.coeFn_sub, Pi.sub_apply, h0]
      simp only [κ, corr, bdryTr, hclosed]
      linear_combination hw (E n) γ (v n) (γ 0) * h2
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm two_ne_zero _ 0).trans
      (norm_endpoint_sub_le hK (hW n) (v n))) (Real.sqrt_nonneg 2)
  set κ' : ℕ → ℝ → ℂ := fun n θ => κ n θ - (θ / (2 * π) : ℝ) * κ n (2 * π)
  obtain ⟨CV, hCV⟩ := exists_lipschitz_extension_of_trace hL hγ
  set M₂ : NNReal := ⟨2 * (c₃ * I₁), by positivity⟩
  have hκ'L : ∀ n, LipschitzOnWith M₂ (κ' n) (Icc 0 (2 * π)) := fun n => by
    refine LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' => ?_
    have h1 := hκL n (2 * π) ⟨by positivity, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩
    rw [hκ0, sub_zero, sub_zero, abs_of_pos Real.two_pi_pos] at h1
    rw [dist_eq_norm, Real.dist_eq, show κ' n θ - κ' n θ' = (κ n θ - κ n θ') -
      ((θ - θ') / (2 * π) : ℝ) * κ n (2 * π) by simp only [κ']; push_cast; ring]
    have h2 : ‖(((θ - θ') / (2 * π) : ℝ) : ℂ) * κ n (2 * π)‖ ≤ c₃ * I₁ * |θ - θ'| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      field_simp
    refine (norm_sub_le _ _).trans ?_
    change _ ≤ 2 * (c₃ * I₁) * |θ - θ'|
    linarith [hκL n θ hθ θ' hθ']
  choose V₂ hV₂L hV₂B hV₂γ using fun n => hCV (κ' n) M₂ (hκ'L n) (by simp [κ', hκ0]) (by simp [κ'])
  -- the extended functions
  set f : ℕ → ℂ → ℂ := fun n z => 2 * hw (E n) γ (v n) z + V₂ n z
  choose Lw hLw using fun n => lipschitzWith_herglotzCoeff (dens_ii (E n) γ (v n)) √(E n) 0
  replace hLw : ∀ n, LipschitzWith (Lw n) (hw (E n) γ (v n)) := hLw
  have hwC := fun n => norm_herglotzCoeff_le (a := dens (E n) γ (v n)) √(E n) 0
  have hfL : ∀ n, LipschitzWith (2 * Lw n + CV * M₂) (f n) := fun n =>
    LipschitzWith.add (LipschitzWith.of_dist_le_mul fun z w => by
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat, ← dist_eq_norm, NNReal.coe_mul,
        NNReal.coe_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hLw n).dist_le_mul z w) two_pos.le) (hV₂L n)
  have hfC : ∀ n z, ‖f n z‖ ≤ 2 * ((2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖dens (E n) γ (v n) φ‖) +
      CV * M₂ := fun n z => (norm_add_le _ _).trans (add_le_add (by
        rw [norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hwC n z) two_pos.le) (hV₂B n z))
  have hfγ : ∀ n, ∀ θ ∈ Icc 0 (2 * π), bdryTr (W n) (v n) θ - f n (γ θ) =
      (θ / (2 * π) : ℝ) * κ n (2 * π) := fun n θ hθ => by
    simp only [f, hV₂γ n θ hθ, κ', κ, corr]
    ring
  set M₃ := 8 * M ^ 2 + 4 * (CV * M₂) ^ 2 * (volume Ω).toReal
  have hM₃ : 0 ≤ M₃ := by positivity
  have hsq : ∀ a b : ℂ, ‖2 * a + b‖ ^ 2 ≤ 8 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := norm_add_le (2 * a) b
    rw [norm_mul, Complex.norm_ofNat] at this
    nlinarith [sq_nonneg (2 * ‖a‖ - ‖b‖), norm_nonneg (2 * a + b), norm_nonneg a, norm_nonneg b]
  have hfin := hb.measure_lt_top (μ := volume)
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  have hcst : ∀ c : ℝ, ∫ _ in Ω, c = (volume Ω).toReal * c := fun c => by
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
  have hvol : 0 ≤ (CV * M₂ : ℝ) ^ 2 * (volume Ω).toReal := by positivity
  have hf1 : ∀ n, ∫ z in Ω, ‖f n z‖ ^ 2 ≤ √M₃ ^ 2 := fun n => by
    rw [Real.sq_sqrt hM₃]
    have h2 := (memLp_hw hb (E n) γ (v n)).integrable_norm_pow two_ne_zero
    refine (integral_mono ((memLp_of_continuous_bounded hb (hfL n).continuous (hfC n)).integrable_norm_pow
      two_ne_zero) ((h2.const_mul 8).add (integrable_const (2 * (CV * M₂ : ℝ) ^ 2))) fun z =>
        (hsq _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (hV₂B n z) 2) two_pos.le))).trans ?_
    refine (integral_add (h2.const_mul 8) (integrable_const _)).trans_le ?_
    rw [integral_const_mul, hcst]
    linarith [hM n]
  have hf2 : ∀ n, ∫ z in Ω, gradSq (f n) z ≤ √M₃ ^ 2 := fun n => by
    rw [Real.sq_sqrt hM₃]
    have hgi : ∀ {f : ℂ → ℂ} {K : NNReal}, LipschitzWith K f → Integrable (gradSq f) (volume.restrict Ω) :=
      fun hf => ((memLp_lip_grad hb hf 0).integrable_norm_pow two_ne_zero).add
        ((memLp_lip_grad hb hf 1).integrable_norm_pow two_ne_zero)
    have h2 := hgi (hLw n)
    refine (integral_mono_ae (hgi (hfL n)) ((h2.const_mul 8).add (integrable_const
      (4 * (CV * M₂ : ℝ) ^ 2))) ?_).trans ((integral_add (h2.const_mul 8) (integrable_const _)).trans_le ?_)
    · filter_upwards [ae_restrict_of_ae (hV₂L n).ae_differentiableAt] with z hz
      have hd : ∀ w, fderiv ℝ (f n) z w = 2 * fderiv ℝ (hw (E n) γ (v n)) z w + fderiv ℝ (V₂ n) z w :=
        fun w => by
          have h1 := (contDiff_hw (E n) γ (v n)).differentiable one_ne_zero z
          rw [show f n = fun z => 2 * hw (E n) γ (v n) z + V₂ n z from rfl,
            fderiv_fun_add (h1.const_mul _) hz, fderiv_const_mul h1]
          rfl
      have hV : ∀ w : ℂ, ‖w‖ = 1 → ‖fderiv ℝ (V₂ n) z w‖ ^ 2 ≤ (CV * M₂ : ℝ) ^ 2 := fun w hw =>
        pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (V₂ n) z).le_of_opNorm_le
          (norm_fderiv_le_of_lipschitz ℝ (hV₂L n)) w).trans_eq (by rw [hw, mul_one]; rfl)) 2
      change ‖_‖ ^ 2 + ‖_‖ ^ 2 ≤ 8 * (‖_‖ ^ 2 + ‖_‖ ^ 2) + _
      rw [hd, hd]
      linarith [hsq (fderiv ℝ (hw (E n) γ (v n)) z 1) (fderiv ℝ (V₂ n) z 1), hV 1 norm_one,
        hsq (fderiv ℝ (hw (E n) γ (v n)) z Complex.I) (fderiv ℝ (V₂ n) z Complex.I), hV _ Complex.norm_I]
    · rw [integral_const_mul, hcst]
      linarith [hM' n]
  obtain ⟨φ, hφ, V, g, hg, hlim, h, hh, hconv⟩ := exists_lip_limit hb hL hγ hfL hfC hf1 hf2
    (Real.sqrt_nonneg _)
  have hfi : ∀ n, IntervalIntegrable (fun s => f n (γ s)) volume 0 (2 * π) := fun n =>
    ((hfL n).continuous.comp hK.continuous).intervalIntegrable _ _
  have hbi : ∀ n, IntervalIntegrable (bdryTr (W n) (v n)) volume 0 (2 * π) := fun n =>
    (continuousOn_bdryTr (hW n) (v n)).intervalIntegrable_of_Icc (by positivity)
  -- the closed transports converge to `h`
  have hconv' : Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr (W (φ n)) (v (φ n)) s - h s‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (by positivity) fun s _ =>
      norm_nonneg _) (fun n => ?_) (g := fun n => (∫ s in (0 : ℝ)..(2 * π), ‖f (φ n) (γ s) - h s‖) +
        2 * π * ‖κ (φ n) (2 * π)‖) (by simpa using hconv.add ((hκ2.comp hφ.tendsto_atTop).const_mul (2 * π)))
    have h1 : ∫ _ in (0 : ℝ)..(2 * π), ‖κ (φ n) (2 * π)‖ = 2 * π * ‖κ (φ n) (2 * π)‖ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← h1, ← intervalIntegral.integral_add ((hfi _).sub hh).norm intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on (by positivity) ((hbi _).sub hh).norm
      (((hfi _).sub hh).norm.add intervalIntegrable_const) fun s hs => ?_
    rw [show bdryTr (W (φ n)) (v (φ n)) s - h s = (f (φ n) (γ s) - h s) +
      (bdryTr (W (φ n)) (v (φ n)) s - f (φ n) (γ s)) by ring, hfγ _ s hs]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1 (by positivity))]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2 hs.2)
  -- compatibility with the Herglotz conormals
  have hE₀₁ : E₀ ≤ E₁ := le_of_tendsto' hEt hE₁'
  have hsqE : ∀ {x}, x ≤ E₁ → |√x| ≤ √E₁ := fun hx => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hx
  have hcomp : ∀ a, IsDirDensity a →
      ∫ s in (0 : ℝ)..(2 * π), conj (herglotzConormal √E₀ a γ s) * h s = 0 := fun a ha => by
    obtain ⟨C, hC, hC'⟩ := norm_herglotzConormal_sub_le hK ha √E₁
    have hmeas : ∀ k, AEStronglyMeasurable (fun s => conj (herglotzConormal k a γ s)) volume := fun k =>
      Complex.continuous_conj.comp_aestronglyMeasurable (herglotzConormal_bounded ha.intervalIntegrable k hK).1
    have h1 := tendsto_integral_mul_bdry (fun n => hbi (φ n)) hh (fun n => hmeas √(E (φ n))) (hmeas √E₀)
      (C := C) (δ := fun n => C * |√(E (φ n)) - √E₀|)
      (fun n s hs => (Complex.norm_conj _).trans_le (hC' _ _ (hsqE (hE₁' _)) (hsqE hE₀₁) s hs).2)
      (fun n s hs => by
        rw [← map_sub, Complex.norm_conj]; exact (hC' _ _ (hsqE (hE₁' _)) (hsqE hE₀₁) s hs).1)
      (fun s hs => (Complex.norm_conj _).trans_le (hC' _ _ (hsqE hE₀₁) (hsqE hE₀₁) s hs).2)
      (by simpa using (((((Real.continuous_sqrt.tendsto _).comp hEt).comp hφ.tendsto_atTop).sub_const
        √E₀).abs.const_mul C)) hconv'
    have h2 : Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π), bdryTr (W (φ n)) (v (φ n)) s *
        conj (herglotzConormal √(E (φ n)) a γ s)) atTop (𝓝 0) := by
      have h3 : ∀ k, herglotzVec ha k (γ 0) = herglotzVec ha 1 (k * γ 0) := fun k => by
        have : ∀ ϕ, planeWave k (γ 0) ϕ = planeWave 1 (k * γ 0) ϕ := fun ϕ => by
          rw [planeWave, planeWave, mul_assoc (k : ℂ), Complex.re_ofReal_mul]
          push_cast; ring_nf
        refine lp.ext (funext fun n => ?_)
        simp only [herglotzVec_apply, herglotzSeq, herglotzCoeff, this]
      have h4 := ((continuous_herglotzVec ha 1).tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp
        (((Real.continuous_sqrt.tendsto _).comp hEt).comp hφ.tendsto_atTop)).mul_const (γ 0))
      refine squeeze_zero_norm (fun n => norm_integral_bdryTr_mul_le hK hclosed (hW _) (v _) ha) ?_
      simp only [h3]
      simpa using (h4.norm.const_mul 2).mul (hU.comp hφ.tendsto_atTop)
    simp only [mul_comm (conj _)]
    exact tendsto_nhds_unique h1 h2
  have hmem : ∀ {ψ : ℂ → ℂ}, Continuous ψ → MemLp (fun z => conj (ψ z)) 2 (volume.restrict Ω) :=
    fun hψ => by
      obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hψ.continuousOn
      exact MemLp.of_bound (Complex.continuous_conj.comp hψ).aestronglyMeasurable C
        ((ae_restrict_mem hL.1.1.measurableSet).mono fun z hz =>
          (Complex.norm_conj _).trans_le (hC z (subset_closure hz)))
  have hdc : ∀ {φ : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ v, ContDiff ℝ (⊤ : ℕ∞) (dirD φ v) :=
    fun hφ v => (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  -- the plane waves on the energy circle
  obtain ⟨p, hp, gp, hgp, hsame⟩ := exists_neumannEigenspace_same_trace hb hL hγ hE₀ hg fun ξ hξ => by
    have he := contDiff_ePlane ξ
    have h1 := doubleLayer_ePlane_eq_zero hK hE₀ ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by positivity)).1 hh) hcomp hξ
    have h2 := ((hlim (lap (ePlane ξ)) (hmem ((hdc (hdc he _) _).continuous.add
      (hdc (hdc he _) _).continuous))).1.add (tendsto_finsetSum Finset.univ fun i _ =>
        (hlim (dirD (ePlane ξ) (coordDir i)) (hmem (hdc he _).continuous)).2 i))
    refine tendsto_nhds_unique h2 (h1 ▸ ?_)
    choose Kd Cd hKd hCd using nice_ePlane ξ
    have hwm : AEStronglyMeasurable (fun s => fderiv ℝ (ePlane ξ) (γ s) (-(Complex.I * deriv γ s)))
        volume := by
      simp only [sum_nrm_mul]
      exact (Finset.measurable_fun_sum _ fun i _ => (measurable_nrm γ i).mul
        ((hdc he (coordDir i)).continuous.comp hK.continuous).measurable).aestronglyMeasurable
    have hwb : ∀ s, ‖fderiv ℝ (ePlane ξ) (γ s) (-(Complex.I * deriv γ s))‖ ≤ ∑ i, K * Cd (coordDir i) :=
      fun s => by
        rw [sum_nrm_mul]
        exact norm_sum_le_of_le _ fun i _ => (norm_mul_le _ _).trans
          (mul_le_mul (norm_nrm_le hK i s) (hCd _ _) (norm_nonneg _) K.2)
    refine (tendsto_integral_mul_bdry (fun n => hfi (φ n)) hh (w := fun _ s => fderiv ℝ (ePlane ξ) (γ s)
      (-(Complex.I * deriv γ s))) (δ := fun _ => 0) (C := ∑ i, K * Cd (coordDir i)) (fun _ => hwm) hwm
        (fun _ s _ => hwb s) (fun _ s _ => by simp) (fun s _ => hwb s) tendsto_const_nhds hconv).congr fun n => doubleLayer_eq_integral hb hL hγ (hfL (φ n))
          (hfC (φ n)) he (nice_ePlane ξ)
  refine ⟨φ, hφ, h, hh, hconv', p, hp, gp, hgp, fun χ hχ i => ?_⟩
  rw [← hsame χ hχ i]
  obtain ⟨Cχ, hCχ⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  have hwm : AEStronglyMeasurable (fun s => χ (γ s) * nrm γ i s) volume :=
    ((hχ.1.continuous.comp hK.continuous).measurable.mul (measurable_nrm γ i)).aestronglyMeasurable
  have hwb : ∀ s, ‖χ (γ s) * nrm γ i s‖ ≤ Cχ * K := fun s => (norm_mul_le _ _).trans
    (mul_le_mul (hCχ _) (norm_nrm_le hK i s) (norm_nonneg _) ((norm_nonneg _).trans (hCχ 0)))
  refine tendsto_nhds_unique (tendsto_integral_mul_bdry (fun n => hfi (φ n)) hh (δ := fun _ => 0)
    (fun _ => hwm) hwm (fun _ s _ => hwb s) (fun _ s _ => by simp) (fun s _ => hwb s)
      tendsto_const_nhds hconv) ?_
  exact ((hlim _ (hmem (hdc hχ.1 (coordDir i)).continuous)).1.add
    ((hlim χ (hmem hχ.1.continuous)).2 i)).congr fun n =>
      integral_by_parts hb hL hγ (hfL (φ n)) (hfC (φ n)) hχ i

/-! ### The rank bound -/

lemma exists_common_subseq {ι : Type*} [Finite ι] {P : ι → (ℕ → ℕ) → Prop}
    (hs : ∀ i (φ ψ : ℕ → ℕ), StrictMono ψ → P i φ → P i (φ ∘ ψ))
    (he : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, P i φ := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, P i φ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    obtain ⟨ψ, hψ, h'⟩ := he i φ hφ
    exact ⟨φ ∘ ψ, hφ.comp hψ, by simpa [h'] using fun j hj => hs j φ ψ hψ (h j hj)⟩

lemma norm_exp_sub_one_sq_le {t A : ℝ} (ht : 0 < t ∧ t < 2 * π) (hA : 0 < A) (h : A < Real.cot (t / 2)) :
    ‖Complex.exp (t * Complex.I) - 1‖ ^ 2 ≤ 2 / A * Real.sin t := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2])
  rw [Real.cot_eq_cos_div_sin, lt_div_iff₀ h1] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im, sub_zero]
  have e1 := Real.sin_two_mul (t / 2)
  have e2 := Real.cos_two_mul (t / 2)
  rw [mul_div_cancel₀ t two_ne_zero] at e1 e2
  have e3 := Real.sin_sq_add_cos_sq (t / 2)
  have e4 := Real.sin_sq_add_cos_sq t
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  nlinarith [mul_lt_mul_of_pos_right h h1]

lemma norm_sq_sum_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {v : Fin n → H} (hv : Orthonormal ℂ v) (a : Fin n → ℂ) :
    ‖∑ k, a k • v k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hv.inner_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]; exact Complex.ofReal_re _

/-- **Resonance rank bound.** Near `E₀ > 0` the monodromy has at most as many eigenvalues close to `1`
on the upper half circle as there are indices `i` with `μ_i = E₀`. -/
theorem uniform_cayley_rank_bound (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) {E₀ : ℝ} (hE₀ : 0 < E₀) {m : ℕ}
    (hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E₀}.encard = m) :
    ∃ A a : ℝ, 0 < a ∧ ∀ E, 0 < E → |E - E₀| < a → CayleyRankBound (monodromyAt γ E) A m := by
  by_contra! hcon
  choose E hE hEa hnot using fun n : ℕ => hcon (n + 1) (1 / (n + 1)) (by positivity)
  simp only [CayleyRankBound, not_forall, not_le] at hnot
  choose N v t hv ht hU hcot hN using hnot
  obtain ⟨K, hK⟩ := hγ.lipschitz
  choose W hW using fun n => transport_exists_of_lipschitz γ hK (E n)
  simp only [fun n => monodromyAt_eq hK (hW n)] at hU
  have hEt : Tendsto E atTop (𝓝 E₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hEa n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨E₁, hE₁⟩ := hEt.bddAbove_range
  have hE₁' : ∀ n, E n ≤ E₁ := fun n => hE₁ (mem_range_self n)
  obtain ⟨C, hC, hco⟩ := coercive hb hL hγ E₁
  have hγ0 := frontier_subset_closure (boundaryParam_mem_frontier hγ 0)
  have hinj := fun n => hwL_injective hb hL.1.1 hγ0 (hE n)
  -- vectors in the span of the first `m + 1` eigenvectors with orthonormal waves
  set v' : ∀ n, Fin (m + 1) → Ell2 := fun n => v n ∘ Fin.castLE (hN n)
  have hv' : ∀ n, Orthonormal ℂ (v' n) := fun n => (hv n).comp _ (Fin.castLE_injective (hN n))
  set L : ∀ n, (Fin (m + 1) → ℂ) →ₗ[ℂ] L2 Ω := fun n =>
    hwL hb (E n) γ ∘ₗ Fintype.linearCombination ℂ (v' n)
  have hL' : ∀ n, Function.Injective (L n) := fun n =>
    (hinj n).comp (hv' n).linearIndependent.fintypeLinearCombination_injective
  have hc : ∀ n, ∃ c : Fin (m + 1) → Fin (m + 1) → ℂ, Orthonormal ℂ fun i => L n (c i) := fun n => by
    have hfr : Module.finrank ℂ (LinearMap.range (L n)) = m + 1 := by
      rw [LinearMap.finrank_range_of_inj (hL' n), Module.finrank_fin_fun]
    set b := (stdOrthonormalBasis ℂ (LinearMap.range (L n))).reindex (finCongr hfr)
    choose c hc using fun i => (b i).2
    refine ⟨c, ?_⟩
    simp only [hc]
    exact b.orthonormal.comp_linearIsometry (LinearMap.range (L n)).subtypeₗᵢ
  choose c hc using hc
  set x : ℕ → Fin (m + 1) → Ell2 := fun n i => ∑ k, c n i k • v' n k
  have hx : ∀ n i, hwL hb (E n) γ (x n i) = L n (c n i) := fun n i => by
    simp [L, x, Fintype.linearCombination_apply]
  -- energy bounds and `(U - 1) x → 0`
  have hCE : ∀ n, C * E n ≤ C * E₁ := fun n => mul_le_mul_of_nonneg_left (hE₁' n) hC
  have hCE₁ : 0 ≤ C * E₁ := (mul_nonneg hC (hE 0).le).trans (hCE 0)
  have hU1 : ∀ n i, ∫ z in Ω, ‖hw (E n) γ (x n i) z‖ ^ 2 = 1 := fun n i => by
    rw [← norm_sq_toLp (memLp_hw hb (E n) γ (x n i))]
    change ‖hwL hb (E n) γ (x n i)‖ ^ 2 = 1
    rw [hx, (hc n).1, one_pow]
  have hsin : ∀ n k, 0 < Real.sin (t n (Fin.castLE (hN n) k)) := fun n k =>
    sin_pos_of_cot_half_pos (ht n _) ((by positivity : (0 : ℝ) < n + 1).trans (hcot n _))
  set S : ℕ → Fin (m + 1) → ℝ := fun n i => ∑ k, ‖c n i k‖ ^ 2 * Real.sin (t n (Fin.castLE (hN n) k))
  have hS0 : ∀ n i, 0 ≤ S n i := fun n i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hsin n k).le
  have hD0 : ∀ n i, 0 ≤ ∫ z in Ω, gradSq (hw (E n) γ (x n i)) z := fun n i =>
    integral_nonneg fun z => by unfold gradSq; positivity
  have hen : ∀ n i, 3 * (∫ z in Ω, gradSq (hw (E n) γ (x n i)) z) + 4 * S n i ≤ C * E₁ := fun n i => by
    have h1 := hco (E n) (hE n) (hE₁' n) (W n) (hW n) (x n i)
    rw [inner_eigen_sum (hv' n) (t := fun k => t n (Fin.castLE (hN n) k)) (fun k => hU n _) (c n i),
      hU1] at h1
    linarith [hCE n]
  have hUx : ∀ n i, ‖monodromy (W n) (x n i) - x n i‖ ^ 2 ≤ C * E₁ * (1 / (n + 1)) := fun n i => by
    have h1 : monodromy (W n) (x n i) - x n i = ∑ k, (c n i k *
        (Complex.exp (t n (Fin.castLE (hN n) k) * Complex.I) - 1)) • v' n k := by
      simp only [x, map_sum, map_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show monodromy (W n) (v' n k) = Complex.exp (t n (Fin.castLE (hN n) k) * Complex.I) •
        v' n k from hU n _]
      module
    rw [h1, norm_sq_sum_smul (hv' n)]
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h2 : ∑ k, ‖c n i k * (Complex.exp (t n (Fin.castLE (hN n) k) * Complex.I) - 1)‖ ^ 2 ≤
        2 / (n + 1) * S n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_sq_le (ht n _) hn (hcot n _)) (sq_nonneg _)
    refine h2.trans ?_
    rw [show 2 / (n + 1 : ℝ) * S n i = 2 * S n i * (1 / (n + 1)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [hen n i, hD0 n i, hS0 n i]) (by positivity)
  have hUt : ∀ i, Tendsto (fun n => ‖monodromy (W n) (x n i) - x n i‖) atTop (𝓝 0) := fun i => by
    have := (squeeze_zero (fun n => sq_nonneg _) (fun n => hUx n i)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C * E₁))).sqrt
    simpa using this
  set M := 1 + C * E₁
  have hM1 : ∀ n i, ∫ z in Ω, ‖hw (E n) γ (x n i) z‖ ^ 2 ≤ M ^ 2 := fun n i => by
    rw [hU1]; nlinarith
  have hM2 : ∀ n i, ∫ z in Ω, gradSq (hw (E n) γ (x n i)) z ≤ M ^ 2 := fun n i => by
    nlinarith [hen n i, hS0 n i, hD0 n i]
  -- a common subsequence
  obtain ⟨φ, hφ, hP⟩ := exists_common_subseq (ι := Fin (m + 1)) (P := fun i φ =>
      (∃ u, Tendsto (fun n => hwL hb (E (φ n)) γ (x (φ n) i)) atTop (𝓝 u)) ∧
      ∃ h : ℝ → ℂ, IntervalIntegrable h volume 0 (2 * π) ∧ Tendsto (fun n =>
        ∫ s in (0 : ℝ)..(2 * π), ‖bdryTr (W (φ n)) (x (φ n) i) s - h s‖) atTop (𝓝 0) ∧
      ∃ p ∈ neumannEigenspace Ω E₀, ∃ gp, IsWeakGradient Ω p gp ∧ ∀ χ, TestFunction univ χ → ∀ j,
        ∫ s in (0 : ℝ)..(2 * π), h s * (χ (γ s) * nrm γ j s) =
          (∫ z in Ω, p z * fderiv ℝ χ z (coordDir j)) + ∫ z in Ω, gp j z * χ z)
    (fun i φ ψ hψ => fun ⟨⟨u, hu⟩, h, hh, hh', hp⟩ => ⟨⟨u, hu.comp hψ.tendsto_atTop⟩, h, hh,
      hh'.comp hψ.tendsto_atTop, hp⟩) (fun i φ hφ => by
        obtain ⟨ψ, hψ, h, hh, hh', hp⟩ := exists_eigen_limit hb hL hγ hE₀ (hEt.comp hφ.tendsto_atTop)
          (fun n => hW (φ n)) (fun n => hM1 (φ n) i) (fun n => hM2 (φ n) i)
            ((hUt i).comp hφ.tendsto_atTop)
        obtain ⟨ψ', hψ', u, hu⟩ := rellich_compact hb hL (fun n => hwL hb (E (φ (ψ n))) γ (x (φ (ψ n)) i))
          (fun n => hwG hb (E (φ (ψ n))) γ (x (φ (ψ n)) i)) (fun n => isWeakGradient_hw hb _ _ _) M
          (fun n => by rw [hx, (hc _).1]; linarith) (fun n j => (abs_le_of_sq_le_sq'
            ((Finset.single_le_sum (f := fun j => ‖hwG hb (E (φ (ψ n))) γ (x (φ (ψ n)) i) j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
                ((sum_norm_sq_hwG hb _ _ _).trans_le (hM2 _ i))) (by positivity)).2)
        exact ⟨ψ ∘ ψ', hψ.comp hψ', ⟨u, hu⟩, h, hh, hh'.comp hψ'.tendsto_atTop, hp⟩)
  choose hu h hh hh' p hp gp hgp hpχ using hP
  choose u hu using hu
  -- a nontrivial combination whose eigenfunction vanishes
  have := finiteDimensional_neumannEigenspace hb hL E₀
  have hfr : Module.finrank ℂ (neumannEigenspace Ω E₀) ≤ m := by
    have := (finrank_neumannEigenspace_le hb hL hE₀.le).trans_eq hm
    exact_mod_cast this
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := Fintype.linearCombination ℂ fun i => (⟨p i, hp i⟩ : neumannEigenspace Ω E₀))
      (by simpa using Nat.lt_succ_of_le hfr))
  have hpd : ∑ i, d i • p i = 0 := by
    simpa [Fintype.linearCombination_apply] using congrArg Subtype.val (LinearMap.mem_ker.1 hd)
  have hgpd : ∑ i, d i • gp i = 0 := by
    have hw : ∀ s : Finset (Fin (m + 1)), IsWeakGradient Ω (∑ i ∈ s, d i • p i) (∑ i ∈ s, d i • gp i) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isWeakGradient_zero
      | insert i s hi ih => simpa only [Finset.sum_insert hi] using (isWeakGradient_smul (hgp i) _).add ih
    exact (hpd ▸ hw Finset.univ).eq_zero_of_zero hL.1.1
  have hlin : ∀ {f : ℂ → ℂ} (_ : TestFunction univ f) (X : Fin (m + 1) → L2 Ω), ∑ i, d i • X i = 0 →
      ∑ i, d i * ∫ z in Ω, X i z * f z = 0 := fun hf X hX => by
    simp only [← inner_toLp_conj (hf.conj.memLp' 2), ← inner_smul_right, ← inner_sum, hX, inner_zero_right]
  have hhd : ∀ᵐ s ∂(volume.restrict (Ioc 0 (2 * π))), ∑ i, d i * h i s = 0 := by
    refine ae_eq_zero_of_integral_comp_mul_deriv hγ (integrable_finsetSum _ fun i _ =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 (hh i)).const_mul _) fun χ hχ => ?_
    obtain ⟨Cχ, hCχ⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
    have hi : ∀ i j, IntervalIntegrable (fun s => h i s * (χ (γ s) * nrm γ j s)) volume 0 (2 * π) :=
      fun i j => by
        have := hh i
        rw [intervalIntegrable_iff] at this ⊢
        exact this.mul_bdd (c := Cχ * K) (((hχ.1.continuous.comp hK.continuous).measurable.mul
          (measurable_nrm γ j)).aestronglyMeasurable) (Eventually.of_forall fun s => (norm_mul_le _ _).trans
            (mul_le_mul (hCχ _) (norm_nrm_le hK j s) (norm_nonneg _) ((norm_nonneg _).trans (hCχ 0))))
    have h0 : ∀ j, ∑ i, d i * ∫ s in (0 : ℝ)..(2 * π), h i s * (χ (γ s) * nrm γ j s) = 0 := fun j => by
      simp only [hpχ _ χ hχ j, mul_add, Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (hlin (hχ.dirD (coordDir j)) p hpd) (hlin hχ (fun i => gp i j) (by
        simpa using congrFun hgpd j))).trans (add_zero 0)
    have hn : ∀ s, deriv γ s = Complex.I * nrm γ 0 s - nrm γ 1 s := fun s => by
      simp only [nrm, coordDir]
      apply Complex.ext <;> simp
    have e : ∀ s, (∑ i, d i * h i s) * χ (γ s) * deriv γ s = ∑ i, (Complex.I * (d i *
        (h i s * (χ (γ s) * nrm γ 0 s))) - d i * (h i s * (χ (γ s) * nrm γ 1 s))) := fun s => by
      rw [hn, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun i _ => (((hi i 0).const_mul _).const_mul _).sub
      ((hi i 1).const_mul _)]
    simp only [intervalIntegral.integral_sub (((hi _ 0).const_mul _).const_mul _) ((hi _ 1).const_mul _),
      intervalIntegral.integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..(2 * π),
      ‖bdryTr (W (φ n)) (∑ i, d i • x (φ n) i) s‖) atTop (𝓝 0) := by
    have hb1 := fun n i => (continuousOn_bdryTr (hW (φ n)) (x (φ n) i)).intervalIntegrable_of_Icc
      (μ := volume) (by positivity)
    have hb2 := fun n i => ((hb1 n i).sub (hh i)).norm.const_mul ‖d i‖
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (by positivity) fun s _ =>
      norm_nonneg _) (fun n => ?_) (g := fun n => ∑ i, ‖d i‖ * ∫ s in (0 : ℝ)..(2 * π),
        ‖bdryTr (W (φ n)) (x (φ n) i) s - h i s‖) (by
          simpa using tendsto_finsetSum Finset.univ fun i _ => (hh' i).const_mul ‖d i‖)
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun i _ => hb2 n i]
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine integral_mono_ae ((continuousOn_bdryTr (hW _) _).intervalIntegrable_of_Icc
      (by positivity)).norm.1 (integrable_finsetSum _ fun i _ => (hb2 n i).1) ?_
    filter_upwards [hhd] with s hs
    have e : bdryTr (W (φ n)) (∑ i, d i • x (φ n) i) s =
        ∑ i, d i * (bdryTr (W (φ n)) (x (φ n) i) s - h i s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_zero]
      have h2 : ∀ y : Ell2, bdryTr (W (φ n)) y s = √2 * ⟪basisVec 0, W (φ n) s y⟫_ℂ := fun y => by
        rw [bdryTr, basisVec, inner_single]
      simp only [h2, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact norm_sum_le_of_le _ fun i _ => (norm_mul_le _ _)
  have hu0 := hw_limit_eq_zero hb hL hγ hE₀ (fun n => hE (φ n)) (hEt.comp hφ.tendsto_atTop)
    (fun n => hW (φ n)) hlim (u := ∑ i, d i • u i) (by
      simpa only [map_sum, map_smul, Function.comp_apply] using
        tendsto_finsetSum Finset.univ fun i _ => (hu i).const_smul (d i))
  have hnorm : Tendsto (fun n => ‖∑ i, d i • hwL hb (E (φ n)) γ (x (φ n) i)‖ ^ 2) atTop
      (𝓝 (‖∑ i, d i • u i‖ ^ 2)) :=
    ((tendsto_finsetSum Finset.univ fun i _ => (hu i).const_smul (d i)).norm).pow 2
  simp only [hx, norm_sq_sum_smul (hc _), hu0, norm_zero] at hnorm
  have h1 := tendsto_nhds_unique hnorm tendsto_const_nhds
  rw [zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h1
  exact hd0 (funext fun i => by simpa using h1 i (Finset.mem_univ i))

end PolyaNeumann
end
