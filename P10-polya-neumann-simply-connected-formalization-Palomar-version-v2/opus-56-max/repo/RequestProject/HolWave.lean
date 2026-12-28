module

public import RequestProject.HerglotzDensity
public import RequestProject.HerglotzGreen
public import RequestProject.HerglotzPoincare
public import RequestProject.TraceIneq
public import RequestProject.NeumannMultiplicity

/-!
# The energy identity for holomorphic-type Herglotz waves

For a Herglotz density `a` let `F_m` be its coefficients and `Y = (√2 F₀, F₁, F₂, …)`.  Along the
boundary `Y' = C_E Y + ε` with `ε = c conj(γ') (√2 F₋₁ e₀ - F₀ e₁)`, `c = -ik/2`.  For the
transport this gives, with `v = Y(γ(0))`, `(U_E - 1) v = ∮ W^* ε` and

  `-4 Im ⟨v, U_E v⟩ = 2k² ∫_Ω (|F₁|² + 2|F₋₁|² - 3|F₀|²) + O((∮ ‖ε‖)²)`.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real InnerProductSpace

noncomputable section
namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} {a : ℝ → ℂ}

/-- `Y = (√2 F₀, F₁, F₂, …)`. -/
def holVec (ha : IsDirDensity a) (k : ℝ) (z : ℂ) : Ell2 :=
  herglotzVec ha k z + (herglotzCoeff k a 0 z / √2) • basisVec 0

/-- The error `ε` of `Y` in the transport equation. -/
def holErr (k : ℝ) (a : ℝ → ℂ) (γ : ℝ → ℂ) (s : ℝ) : Ell2 :=
  (-(Complex.I * k / 2) * conj (deriv γ s)) •
    ((√2 * herglotzCoeff k a (-1) (γ s)) • basisVec 0 - herglotzCoeff k a 0 (γ s) • basisVec 1)

lemma norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  simp [basisVec, lp.norm_single]

lemma transportCoeff_basisVec_zero (s : ℝ) : transportCoeff γ E s (basisVec 0) =
    (-(Complex.I * √E / 2) * conj (deriv γ s) * √2) • basisVec 1 := by
  refine lp.ext (funext fun n => ?_)
  rw [transportCoeff_apply_coord]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec, lp.single_apply]
  rcases n with _ | _ | n <;> (simp [shiftWeight, lp.single_apply]; try ring)

lemma continuous_holVec (ha : IsDirDensity a) (k : ℝ) : Continuous (holVec ha k) :=
  (continuous_herglotzVec ha k).add
    (((continuous_herglotzCoeff ha.intervalIntegrable k 0).div_const _).smul continuous_const)

lemma holErr_bound (hK : LipschitzWith K γ) (ha : IsDirDensity a) (k : ℝ) :
    AEStronglyMeasurable (holErr k a γ) volume ∧ ∃ B, ∀ s, ‖holErr k a γ s‖ ≤ B := by
  have hc := fun m => (continuous_herglotzCoeff ha.intervalIntegrable k m).comp hK.continuous
  refine ⟨((Complex.continuous_conj.measurable.comp (measurable_deriv γ)).const_mul
    _).aestronglyMeasurable.smul (((continuous_const.mul (hc (-1))).smul continuous_const).sub
      ((hc 0).smul continuous_const)).aestronglyMeasurable, ?_⟩
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖
  refine ⟨‖Complex.I * k / 2‖ * K * (√2 * A + A), fun s => ?_⟩
  have hA := fun m => norm_herglotzCoeff_le (a := a) k m (γ s)
  rw [holErr, norm_smul, norm_mul, norm_neg, Complex.norm_conj]
  gcongr
  · exact norm_deriv_le_of_lipschitz hK
  · refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, norm_mul, norm_basisVec, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    gcongr <;> exact hA _

theorem holVec_driven (hK : LipschitzWith K γ) (ha : IsDirDensity a) (θ : ℝ) :
    holVec ha √E (γ θ) = holVec ha √E (γ 0) +
      ∫ s in (0 : ℝ)..θ, (transportCoeff γ E s (holVec ha √E (γ s)) + holErr √E a γ s) := by
  have hai := ha.intervalIntegrable
  have happ : Continuous fun p : (Ell2 →L[ℂ] Ell2) × Ell2 => p.1 p.2 := by fun_prop
  have hint : ∀ {y f : ℝ → Ell2}, Continuous y → AEStronglyMeasurable f volume →
      (∃ B, ∀ s, ‖f s‖ ≤ B) →
      IntervalIntegrable (fun s => transportCoeff γ E s (y s) + f s) volume 0 θ := by
    rintro y f hy hf ⟨B, hB⟩
    obtain ⟨M, hM⟩ : ∃ M, ∀ s, ‖transportCoeff γ E s‖ ≤ M := ⟨_, transportCoeff_norm_le γ E hK⟩
    refine IntervalIntegrable.mono_fun' ((hy.norm.const_mul M).add continuous_const
      |>.intervalIntegrable 0 θ) ((happ.comp_aestronglyMeasurable
        ((transportCoeff_aestronglyMeasurable γ E).prodMk hy.aestronglyMeasurable)).add hf).restrict
      (Eventually.of_forall fun s => (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))) (hB s)))
  obtain ⟨hgm, B, hgB⟩ := herglotzConormal_bounded hai √E hK
  have h1 := herglotz_driven ha hK E θ
  have h0 := herglotzCoeff_comp_eq hai √E 0 hK θ
  have hyc := (continuous_herglotzVec ha √E).comp hK.continuous
  have hi1 := hint hyc ((hgm.const_mul (-(Complex.I / (√2 : ℂ)))).smul_const (basisVec 0))
    ⟨‖(-(Complex.I / (√2 : ℂ)))‖ * B * ‖basisVec 0‖, fun s => by
      rw [norm_smul, norm_mul]; gcongr; exact hgB s⟩
  have hi2 := hint ((continuous_holVec ha √E).comp hK.continuous) (holErr_bound hK ha √E).1
    (holErr_bound hK ha √E).2
  have key : ∀ s, (transportCoeff γ E s (holVec ha √E (γ s)) + holErr √E a γ s) -
      (transportCoeff γ E s (herglotzVec ha √E (γ s)) +
        (-(Complex.I / (√2 : ℂ)) * herglotzConormal √E a γ s) • basisVec 0) =
      ((-(Complex.I * √E / 2) * (deriv γ s * herglotzCoeff √E a (0 + 1) (γ s) +
        conj (deriv γ s) * herglotzCoeff √E a (0 - 1) (γ s))) / √2) • basisVec 0 := fun s => by
    have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
    have h2' : (√2 : ℂ) ≠ 0 := by simp
    rw [holVec, map_add, map_smul, transportCoeff_basisVec_zero, holErr, herglotzConormal_eq hai,
      zero_add, zero_sub]
    match_scalars
    all_goals field_simp
    all_goals first
      | ring1
      | linear_combination -(√E * conj (deriv γ s) * herglotzCoeff √E a (-1) (γ s)) * h2
  rw [holVec, holVec, h1, h0, add_div, add_smul, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_smul_const]
  simp_rw [← key]
  erw [intervalIntegral.integral_sub hi2 hi1]
  simp only [Function.comp_apply]
  abel

/-- `(U_E - 1) v = ∮ W^* ε` and `W(θ) v = Y(θ) - W(θ) ∫₀^θ W^* ε` for `v = Y(0)`. -/
theorem holVec_transport (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (ha : IsDirDensity a)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : holVec ha √E (γ θ) = W θ (holVec ha √E (γ 0) +
      ∫ s in (0 : ℝ)..θ, ContinuousLinearMap.adjoint (W s) (holErr √E a γ s)) :=
  driven_eq_transport hK hW (holErr_bound hK ha _).1 (holErr_bound hK ha _).2.choose_spec
    (((continuous_holVec ha _).comp hK.continuous).continuousOn)
    (fun θ _ => holVec_driven hK ha θ) θ hθ

/-- Green's formula for products of consecutive Herglotz coefficients. -/
theorem integral_herglotzCoeff_mul_conj (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (ha : IntervalIntegrable a volume 0 (2 * π)) (k : ℝ) (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), herglotzCoeff k a m (γ θ) * conj (herglotzCoeff k a (m - 1) (γ θ)) *
      deriv γ θ = ((-k * ∫ z in Ω, (‖herglotzCoeff k a m z‖ ^ 2 -
        ‖herglotzCoeff k a (m - 1) z‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨C, hC⟩ := lipschitzWith_herglotzCoeff ha k m
  obtain ⟨D, hD⟩ := lipschitzWith_herglotzCoeff ha k (m - 1)
  have hB := fun m z => norm_herglotzCoeff_le (a := a) k m z
  have hD' := Complex.isometry_conj.lipschitzWith.comp hD
  have hB' : ∀ z, ‖conj (herglotzCoeff k a (m - 1) z)‖ ≤ _ := fun z =>
    (Complex.norm_conj _).trans_le (hB _ z)
  obtain ⟨L, hL'⟩ := lipschitzWith_mul_of_bounded hC hD' (hB m) hB'
  refine (integral_boundary_eq_dbar_of_bounded hb hL hγ hL' fun z => (norm_mul_le _ _).trans
    (mul_le_mul (hB m z) (hB' z) (norm_nonneg _) ((norm_nonneg _).trans (hB 0 0)))).trans ?_
  have h : ∀ z, dbar (fun x => herglotzCoeff k a m x * conj (herglotzCoeff k a (m - 1) x)) z =
      Complex.I * k / 2 * ((‖herglotzCoeff k a m z‖ ^ 2 - ‖herglotzCoeff k a (m - 1) z‖ ^ 2 : ℝ) :
        ℂ) := fun z => by
    obtain ⟨hF, hFL⟩ := herglotzCoeff_hasFDerivAt' ha k m z
    obtain ⟨hG, hGL⟩ := herglotzCoeff_hasFDerivAt' ha k (m - 1) z
    rw [dbar_mul_conj hF hFL hG hGL, sub_add_cancel]
    push_cast [← Complex.mul_conj']
    simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  simp only [Function.comp_def, h]
  rw [integral_const_mul, integral_complex_ofReal]
  push_cast
  linear_combination (k * ∫ z in Ω, (‖herglotzCoeff k a m z‖ ^ 2 -
    ‖herglotzCoeff k a (m - 1) z‖ ^ 2) : ℂ) * Complex.I_sq

lemma inner_basisVec_right (y : Ell2) (n : ℕ) : ⟪y, basisVec n⟫_ℂ = conj ((y : ℕ → ℂ) n) := by
  rw [← inner_conj_symm, basisVec, inner_single]

lemma holVec_apply (ha : IsDirDensity a) (k : ℝ) (z : ℂ) (n : ℕ) : (holVec ha k z : ℕ → ℂ) n =
    herglotzSeq k a z n + herglotzCoeff k a 0 z / √2 * (basisVec 0 : ℕ → ℂ) n := rfl

lemma holVec_zero (ha : IsDirDensity a) (k : ℝ) (z : ℂ) :
    (holVec ha k z : ℕ → ℂ) 0 = √2 * herglotzCoeff k a 0 z := by
  have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
  have h2' : (√2 : ℂ) ≠ 0 := by simp
  rw [holVec_apply]
  simp only [basisVec, lp.single_apply_self, herglotzSeq, ite_true]
  field_simp
  linear_combination -herglotzCoeff k a 0 z * h2

lemma holVec_succ (ha : IsDirDensity a) (k : ℝ) (z : ℂ) (n : ℕ) :
    (holVec ha k z : ℕ → ℂ) (n + 1) = herglotzCoeff k a (n + 1 : ℕ) z := by
  rw [holVec_apply]
  simp [basisVec, herglotzSeq, lp.single_apply]

lemma holVec_one (ha : IsDirDensity a) (k : ℝ) (z : ℂ) :
    (holVec ha k z : ℕ → ℂ) 1 = herglotzCoeff k a 1 z := holVec_succ ha k z 0

lemma inner_holVec_holErr (ha : IsDirDensity a) (k s : ℝ) :
    ⟪holVec ha k (γ s), holErr k a γ s⟫_ℂ = -(Complex.I * k / 2) *
      conj (2 * (herglotzCoeff k a 0 (γ s) * conj (herglotzCoeff k a (0 - 1) (γ s)) * deriv γ s) -
        herglotzCoeff k a 1 (γ s) * conj (herglotzCoeff k a (1 - 1) (γ s)) * deriv γ s) := by
  have h2 : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul]; norm_num
  simp only [holErr, inner_smul_right, inner_sub_right, inner_basisVec_right, holVec_zero,
    holVec_one, map_mul, map_sub, Complex.conj_conj, Complex.conj_ofReal, map_ofNat, zero_sub,
    sub_self]
  linear_combination -(Complex.I * k / 2) * conj (deriv γ s) * herglotzCoeff k a (-1) (γ s) *
    conj (herglotzCoeff k a 0 (γ s)) * h2

lemma intervalIntegrable_of_bound' {G : Type*} [NormedAddCommGroup G] {f : ℝ → G} {B : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 (2 * π))))
    (hB : ∀ s ∈ Icc 0 (2 * π), ‖f s‖ ≤ B) : IntervalIntegrable f volume 0 (2 * π) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).2
    (Integrable.of_bound hf B ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hB)))

/-- The energy identity. -/
theorem holVec_energy (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hW : IsTransport γ E W) (ha : IsDirDensity a) :
    ‖monodromy W (holVec ha √E (γ 0)) - holVec ha √E (γ 0)‖ ≤
        ∫ s in (0 : ℝ)..(2 * π), ‖holErr √E a γ s‖ ∧
      2 * √E ^ 2 * (∫ z in Ω, (‖herglotzCoeff √E a 1 z‖ ^ 2 + 2 * ‖herglotzCoeff √E a (-1) z‖ ^ 2 -
          3 * ‖herglotzCoeff √E a 0 z‖ ^ 2)) - 4 * (∫ s in (0 : ℝ)..(2 * π), ‖holErr √E a γ s‖) ^ 2 ≤
        -4 * (⟪holVec ha √E (γ 0), monodromy W (holVec ha √E (γ 0))⟫_ℂ).im := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨hεm, D, hεD⟩ := holErr_bound (γ := γ) hK ha √E
  set v := holVec ha √E (γ 0) with hv
  set ε := holErr √E a γ
  set B := ∫ s in (0 : ℝ)..(2 * π), ‖ε s‖
  set q : ℝ → Ell2 := fun θ => ∫ s in (0 : ℝ)..θ, ContinuousLinearMap.adjoint (W s) (ε s)
  have hu : ∀ θ ∈ Icc 0 (2 * π), W θ ∈ unitary (Ell2 →L[ℂ] Ell2) := fun θ hθ =>
    transport_mem_unitary hK hW hθ
  have hεi : ∀ x y, IntervalIntegrable (fun s => ‖ε s‖) volume x y := fun x y =>
    intervalIntegrable_of_bounded hεm.norm (fun s => by rw [norm_norm]; exact hεD s) x y
  have hadj : ∀ s ∈ Icc 0 (2 * π), ∀ x, ‖ContinuousLinearMap.adjoint (W s) x‖ ≤ ‖x‖ := fun s hs x =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [LinearIsometryEquiv.norm_map]; exact norm_le_one_of_mem_unitary (hu s hs)))
  have hq : ∀ θ ∈ Icc 0 (2 * π), ‖q θ‖ ≤ B := fun θ hθ =>
    (intervalIntegral.norm_integral_le_of_norm_le hθ.1 (Eventually.of_forall fun s hs =>
      hadj s ⟨hs.1.le, hs.2.trans hθ.2⟩ _) (hεi _ _)).trans
      (intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2
        (Eventually.of_forall fun s => norm_nonneg _) (hεi _ _))
  have h2π := hq _ ⟨hπ, le_rfl⟩
  have hU : monodromy W v = v + q (2 * π) := by
    have h := holVec_transport hK hW ha ⟨hπ, le_rfl⟩
    rw [show γ (2 * π) = γ 0 by simpa using hγ.periodic 0] at h
    refine (congrArg (monodromy W) h).trans ?_
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.comp_apply]
    exact congrArg (fun A : Ell2 →L[ℂ] Ell2 => A _) (Unitary.star_mul_self_of_mem (hu _ ⟨hπ, le_rfl⟩))
  refine ⟨by rw [hU, add_sub_cancel_left]; exact h2π, ?_⟩
  have hcW : ∀ x : Ell2, ContinuousOn (fun s => W s x) (Icc 0 (2 * π)) := fun x =>
    hW.1.clm_apply continuousOn_const
  have : SecondCountableTopologyEither ℝ (Ell2 →L[ℂ] Ell2) :=
    secondCountableTopologyEither_of_left _ _
  have happ : Continuous fun p : (Ell2 →L[ℂ] Ell2) × Ell2 => p.1 p.2 := by fun_prop
  have hWε : IntervalIntegrable (fun s => ContinuousLinearMap.adjoint (W s) (ε s)) volume 0
      (2 * π) := intervalIntegrable_of_bound' (happ.comp_aestronglyMeasurable₂
        (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
          (hW.1.aestronglyMeasurable measurableSet_Icc)) hεm.restrict)
      fun s hs => (hadj s hs _).trans (hεD s)
  have hin : ∀ {y : ℝ → Ell2}, ContinuousOn y (Icc 0 (2 * π)) →
      IntervalIntegrable (fun s => ⟪y s, ε s⟫_ℂ) volume 0 (2 * π) := fun hy => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    exact intervalIntegrable_of_bound' ((hy.aestronglyMeasurable measurableSet_Icc).inner
      hεm.restrict) fun s hs => (norm_inner_le_norm _ _).trans
        (mul_le_mul (hM s hs) (hεD s) (norm_nonneg _) ((norm_nonneg _).trans (hM s hs)))
  have hG1 := hin (y := fun s => holVec ha √E (γ s))
    (((continuous_holVec ha √E).comp hK.continuous).continuousOn)
  have hG3 := hin (hcW v)
  have e1 : ⟪v, q (2 * π)⟫_ℂ = ∫ s in (0 : ℝ)..(2 * π), ⟪W s v, ε s⟫_ℂ := by
    simpa [ContinuousLinearMap.adjoint_inner_right] using
      ((innerSL ℂ v).intervalIntegral_comp_comm hWε).symm
  have e2 : ∀ s ∈ Icc 0 (2 * π), ⟪holVec ha √E (γ s), ε s⟫_ℂ - ⟪W s v, ε s⟫_ℂ =
      ⟪W s (q s), ε s⟫_ℂ := fun s hs => by
    rw [holVec_transport hK hW ha hs, map_add, inner_add_left, add_sub_cancel_left]
  have e3 : ‖(∫ s in (0 : ℝ)..(2 * π), ⟪holVec ha √E (γ s), ε s⟫_ℂ) - ⟪v, q (2 * π)⟫_ℂ‖ ≤
      B * B := by
    rw [e1, ← intervalIntegral.integral_sub hG1 hG3]
    refine (intervalIntegral.norm_integral_le_of_norm_le hπ (Eventually.of_forall fun s hs => ?_)
      ((hεi 0 (2 * π)).const_mul B)).trans_eq (intervalIntegral.integral_const_mul _ _)
    have hs' := Ioc_subset_Icc_self hs
    rw [e2 s hs']
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((W s).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_one_of_mem_unitary (hu s hs'))).trans (hq s hs'))
  -- the principal part
  have e4 : ∫ s in (0 : ℝ)..(2 * π), ⟪holVec ha √E (γ s), ε s⟫_ℂ = -(Complex.I * √E / 2) *
      ((-√E * (2 * (∫ z in Ω, (‖herglotzCoeff √E a 0 z‖ ^ 2 - ‖herglotzCoeff √E a (0 - 1) z‖ ^ 2)) -
        ∫ z in Ω, (‖herglotzCoeff √E a 1 z‖ ^ 2 - ‖herglotzCoeff √E a (1 - 1) z‖ ^ 2)) : ℝ) : ℂ) := by
    have hii : ∀ m, IntervalIntegrable (fun s => herglotzCoeff √E a m (γ s) *
        conj (herglotzCoeff √E a (m - 1) (γ s)) * deriv γ s) volume 0 (2 * π) := fun m =>
      intervalIntegrable_comp_mul_deriv (G := fun z => herglotzCoeff √E a m z *
        conj (herglotzCoeff √E a (m - 1) z)) hK ((continuous_herglotzCoeff ha.intervalIntegrable _ _).mul
          (Complex.continuous_conj.comp (continuous_herglotzCoeff ha.intervalIntegrable _ _)))
    simp only [ε, inner_holVec_holErr]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_conj,
      intervalIntegral.integral_sub ((hii 0).const_mul 2) (hii 1),
      intervalIntegral.integral_const_mul, integral_herglotzCoeff_mul_conj hb hL hγ
        ha.intervalIntegrable, integral_herglotzCoeff_mul_conj hb hL hγ ha.intervalIntegrable]
    simp only [map_sub, map_mul, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring
  have hi : ∀ m, IntegrableOn (fun z => ‖herglotzCoeff √E a m z‖ ^ 2) Ω := fun m =>
    integrable_norm_sq_of_bounded hb.measure_lt_top (continuous_herglotzCoeff ha.intervalIntegrable _ m)
      (norm_herglotzCoeff_le _ m)
  have e5 : (∫ z in Ω, (‖herglotzCoeff √E a 1 z‖ ^ 2 + 2 * ‖herglotzCoeff √E a (-1) z‖ ^ 2 -
      3 * ‖herglotzCoeff √E a 0 z‖ ^ 2)) = (∫ z in Ω, ‖herglotzCoeff √E a 1 z‖ ^ 2) +
        2 * (∫ z in Ω, ‖herglotzCoeff √E a (-1) z‖ ^ 2) - 3 * ∫ z in Ω, ‖herglotzCoeff √E a 0 z‖ ^ 2 := by
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul]
    exacts [hi 1, (hi (-1)).const_mul 2, (hi 1).add ((hi (-1)).const_mul 2), (hi 0).const_mul 3]
  rw [integral_sub (hi 0) (hi _), integral_sub (hi 1) (hi _), zero_sub, sub_self] at e4
  have e6 := (Complex.abs_im_le_norm _).trans e3
  rw [Complex.sub_im, e4] at e6
  have e7 : (⟪v, v⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) v
  rw [hU, inner_add_right, Complex.add_im, e7, e5]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im] at e6
  linear_combination 4 * (abs_le.1 e6).1

/-- The derivative of `|F_m|²` along the boundary. -/
lemma sq_coeff_sub (hK : LipschitzWith K γ) (ha : IntervalIntegrable a volume 0 (2 * π)) (k : ℝ)
    (m : ℤ) (θ : ℝ) : ‖herglotzCoeff k a m (γ θ)‖ ^ 2 - ‖herglotzCoeff k a m (γ 0)‖ ^ 2 =
      ∫ s in (0 : ℝ)..θ, k * ((deriv γ s * herglotzCoeff k a (m + 1) (γ s) *
        conj (herglotzCoeff k a m (γ s))).im - (deriv γ s * herglotzCoeff k a m (γ s) *
          conj (herglotzCoeff k a (m - 1) (γ s))).im) := by
  obtain ⟨C, hC⟩ := lipschitzWith_herglotzCoeff ha k m
  have hB := norm_herglotzCoeff_le (a := a) k m
  obtain ⟨L, hL⟩ := lipschitzWith_mul_of_bounded hC (Complex.isometry_conj.lipschitzWith.comp hC)
    hB (fun z => (Complex.norm_conj _).trans_le (hB z))
  have h := integral_deriv_of_lipschitz (hL.comp hK) 0 θ
  have e : ∀ z, herglotzCoeff k a m z * conj (herglotzCoeff k a m z) =
    ((‖herglotzCoeff k a m z‖ ^ 2 : ℝ) : ℂ) := fun z => by push_cast; exact Complex.mul_conj' _
  simp only [Function.comp_def, e] at h
  rw [← Complex.ofReal_inj, Complex.ofReal_sub, ← h, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hK.ae_differentiableAt] with s hs _
  obtain ⟨T, hT, hTw⟩ := hasFDerivAt_herglotzCoeff ha k m (γ s)
  have h1 := hT.comp_hasDerivAt s hs.hasDerivAt
  have h2 := h1.mul h1.star
  simp only [← e]
  refine (h2.deriv).trans ?_
  simp only [Function.comp_apply, hTw]
  apply Complex.ext <;> simp <;> ring

/-- For holomorphic-type waves `F₋₁` is controlled on the boundary by `∮ |F₀|`. -/
theorem norm_neg_one_coeff_le (hK : LipschitzWith K γ) (ha : IsDirDensity a) (k : ℝ)
    (h0 : ∀ j : ℕ, herglotzCoeff k a (-(j + 1 : ℕ)) (γ 0) = 0) {T θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    ‖herglotzCoeff k a (-1) (γ θ)‖ ≤ |k| * K * ∫ s in (0 : ℝ)..T, ‖herglotzCoeff k a 0 (γ s)‖ := by
  have hai := ha.intervalIntegrable
  set F : ℤ → ℝ → ℂ := fun m s => herglotzCoeff k a m (γ s) with hF
  have hc : ∀ m, Continuous (F m) := fun m => (continuous_herglotzCoeff hai k m).comp hK.continuous
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖
  have hA : ∀ m s, ‖F m s‖ ≤ A := fun m s => norm_herglotzCoeff_le k m _
  -- the flux between consecutive modes
  set g : ℤ → ℝ → ℝ := fun m s => (deriv γ s * F (m + 1) s * conj (F m s)).im with hg
  have hgb : ∀ m s, |g m s| ≤ K * (‖F (m + 1) s‖ * ‖F m s‖) := fun m s => by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hK) (by positivity)
  have hgA : ∀ m s, K * (‖F (m + 1) s‖ * ‖F m s‖) ≤ K * (A * A) := fun m s =>
    mul_le_mul_of_nonneg_left (mul_le_mul (hA _ s) (hA m s) (norm_nonneg _)
      ((norm_nonneg _).trans (hA 0 0))) K.2
  have hgi : ∀ m x y, IntervalIntegrable (g m) volume x y := fun m x y =>
    intervalIntegrable_of_bounded (Complex.measurable_im.comp (((measurable_deriv γ).mul
      (hc _).measurable).mul (Complex.continuous_conj.measurable.comp
        (hc _).measurable))).aestronglyMeasurable (B := K * (A * A)) (fun s => (hgb m s).trans
          (hgA m s)) x y
  have hsum : ∀ t (M : ℕ), ∑ j ∈ Finset.range M, ‖F (-(j + 1 : ℕ)) t‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, k * (g (-1) s - g (-(M + 1 : ℕ)) s) := fun t M => by
    induction M with
    | zero => simp
    | succ M ih =>
      have h : ‖F (-(M + 1 : ℕ)) t‖ ^ 2 =
          ∫ s in (0 : ℝ)..t, k * (g (-(M + 1 : ℕ)) s - g (-(M + 1 + 1 : ℕ)) s) := by
        have h := sq_coeff_sub hK hai k (-(M + 1 : ℕ)) t
        rw [h0, norm_zero, zero_pow two_ne_zero, sub_zero] at h
        refine h.trans (intervalIntegral.integral_congr fun s _ => ?_)
        simp only [hg, hF, show (-(M + 1 : ℕ) - 1 : ℤ) = -(M + 1 + 1 : ℕ) by push_cast; ring,
          show (-(M + 1 + 1 : ℕ) + 1 : ℤ) = -(M + 1 : ℕ) by push_cast; ring]
      rw [Finset.sum_range_succ, ih, h, ← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun s _ => by ring
      all_goals exact ((hgi _ _ _).sub (hgi _ _ _)).const_mul k
  have hF0 : ∀ s, Tendsto (fun M : ℕ => ‖F (-(M + 1 : ℕ)) s‖) atTop (𝓝 0) := fun s => by
    have h := ((summable_sq_herglotzCoeff ha k (γ s)).comp_injective
      (i := fun M : ℕ => (-(M + 1 : ℕ) : ℤ)) fun x y h => by simpa using h).tendsto_atTop_zero
    simpa [Function.comp_def, hF] using h.sqrt
  have hlim : ∀ t, Tendsto (fun M : ℕ => ∫ s in (0 : ℝ)..t, k * (g (-1) s - g (-(M + 1 : ℕ)) s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, k * (g (-1) s - 0))) := fun t => by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => |k| * (K * (A * A) + K * (A * A))) (Eventually.of_forall fun M =>
        (((hgi (-1) 0 t).sub (hgi (-(M + 1 : ℕ)) 0 t)).const_mul k).def'.aestronglyMeasurable)
      (Eventually.of_forall fun M => Eventually.of_forall fun s _ => ?_) intervalIntegrable_const
      (Eventually.of_forall fun s _ => ((tendsto_const_nhds.sub ?_).const_mul k))
    · have h1 := (hgb (-1) s).trans (hgA (-1) s)
      have h2 := (hgb (-(M + 1 : ℕ)) s).trans (hgA _ s)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (abs_nonneg k)
    · refine squeeze_zero_norm (fun M => (hgb _ s).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hA _ s) (norm_nonneg _)) K.2)) ?_
      simpa using ((hF0 s).const_mul A).const_mul (K : ℝ)
  -- the supremum of `|F₋₁|`
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    ⟨θ, hθ⟩ (hc (-1)).norm.continuousOn
  refine (hmax hθ).trans ?_
  set S := ‖F (-1) t‖
  set I := ∫ s in (0 : ℝ)..T, ‖F 0 s‖
  have h1 : S ^ 2 ≤ ∫ s in (0 : ℝ)..t, k * (g (-1) s - 0) := by
    refine ge_of_tendsto (hlim t) (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
    rw [← hsum]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_range.2 hM))
    simp [S]
  have h2 : ∫ s in (0 : ℝ)..t, k * (g (-1) s - 0) ≤ |k| * (K * S) * I := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs => ?_) (((hc 0).norm.intervalIntegrable _ _).const_mul
        (|k| * (K * S)))).trans ?_)
    · rw [sub_zero, norm_mul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hgb _ s).trans ?_) (abs_nonneg k)
      have := hmax ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [mem_ofPred_eq] at this
      rw [mul_assoc, mul_comm S]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (norm_nonneg _)) K.2
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s => norm_nonneg _) ((hc 0).norm.intervalIntegrable _ _))
          (by positivity)
  change S ≤ _
  rcases (norm_nonneg (F (-1) t)).eq_or_lt with h | h
  · have hI : 0 ≤ I := intervalIntegral.integral_nonneg (hθ.1.trans hθ.2) fun s _ => norm_nonneg _
    rw [show S = 0 from h.symm]
    positivity
  · nlinarith [h1.trans h2]

end PolyaNeumann
end
