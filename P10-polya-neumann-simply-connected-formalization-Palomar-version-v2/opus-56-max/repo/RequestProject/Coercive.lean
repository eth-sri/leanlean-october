module

public import RequestProject.HolWave
public import RequestProject.CutPhase

/-!
# Coercivity of the monodromy form and its consequences

For `v ∈ ℓ²` let `hw E γ v` be the holomorphic-type Herglotz wave with modified coefficient vector
`v` at `γ(0)`.  On a bounded Lipschitz domain, for `0 < E ≤ E₁`,

  `-4 Im ⟨v, U_E v⟩ ≥ 3 ∫_Ω |∇ hw v|² - C E ∫_Ω |hw v|²`   (`coercive`).

Hence `U_E ≠ 1` (`monodromy_ne_one`), and at small energies at most one eigenvalue of `U_E` lies on
the open upper half circle (`small_energy_cayley_rank_bound`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ComplexConjugate Real InnerProductSpace

noncomputable section
namespace PolyaNeumann

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}

/-- The density of the holomorphic-type wave with modified coefficient vector `v` at `γ 0`. -/
def dens (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) : ℝ → ℂ :=
  synthDens √E (γ 0) (v - ((v : ℕ → ℂ) 0 / 2) • basisVec 0)

lemma isDirDensity_dens (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) : IsDirDensity (dens E γ v) :=
  isDirDensity_synthDens _ _ _

lemma holVec_dens (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) :
    holVec (isDirDensity_dens E γ v) √E (γ 0) = v := by
  have h : ((v - ((v : ℕ → ℂ) 0 / 2) • basisVec 0 : Ell2) : ℕ → ℂ) 0 = (v : ℕ → ℂ) 0 / 2 := by
    change (v : ℕ → ℂ) 0 - (v : ℕ → ℂ) 0 / 2 * (basisVec 0 : ℕ → ℂ) 0 = _
    simp only [basisVec, lp.single_apply_self]
    ring
  rw [holVec]
  unfold dens
  rw [herglotzVec_synthDens, herglotzCoeff_synthDens, synthCoeff, h]
  simp

lemma herglotzCoeff_dens_neg (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) (j : ℕ) :
    herglotzCoeff √E (dens E γ v) (-(j + 1 : ℕ)) (γ 0) = 0 :=
  herglotzCoeff_synthDens_neg _ _ _ _ j.succ_pos

/-- The holomorphic-type wave, as a linear function of `v`. -/
def hw (E : ℝ) (γ : ℝ → ℂ) : Ell2 →ₗ[ℂ] (ℂ → ℂ) where
  toFun v := herglotzCoeff √E (dens E γ v) 0
  map_add' v w := by
    have e : v + w - ((v + w : Ell2) 0 / 2) • basisVec 0 = (v - ((v : ℕ → ℂ) 0 / 2) • basisVec 0) +
        (w - ((w : ℕ → ℂ) 0 / 2) • basisVec 0) := by
      rw [show ((v + w : Ell2) : ℕ → ℂ) 0 = (v : ℕ → ℂ) 0 + (w : ℕ → ℂ) 0 from rfl]; module
    funext z
    rw [dens, e, herglotzCoeff_congr_ae (synthDens_add_ae _ _ _ _), herglotzCoeff_add
      (isDirDensity_synthDens _ _ _) (isDirDensity_synthDens _ _ _)]
    rfl
  map_smul' c v := by
    have e : c • v - ((c • v : Ell2) 0 / 2) • basisVec 0 =
        c • (v - ((v : ℕ → ℂ) 0 / 2) • basisVec 0) := by
      rw [show ((c • v : Ell2) : ℕ → ℂ) 0 = c * (v : ℕ → ℂ) 0 from rfl]; module
    funext z
    rw [dens, e, herglotzCoeff_congr_ae (synthDens_smul_ae _ _ _ _), herglotzCoeff_smul]
    rfl

lemma hw_apply (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) : hw E γ v = herglotzCoeff √E (dens E γ v) 0 := rfl

lemma dens_ii (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) : IntervalIntegrable (dens E γ v) volume 0 (2 * π) :=
  (isDirDensity_dens E γ v).intervalIntegrable

lemma integral_holErr_le {E₁ T : ℝ} (hK : LipschitzWith K γ) (hE₁ : E ≤ E₁) (v : Ell2)
    (hT : T ∈ Icc 0 (2 * π)) : ∫ s in (0 : ℝ)..T, ‖holErr √E (dens E γ v) γ s‖ ≤
      √E * (K / 2 * (√2 * √E₁ * K * (2 * π) + 1)) * ∫ s in (0 : ℝ)..T, ‖hw E γ v (γ s)‖ := by
  have hc : Continuous fun s => ‖hw E γ v (γ s)‖ :=
    ((continuous_herglotzCoeff (dens_ii E γ v) √E 0).comp hK.continuous).norm
  set I := ∫ s in (0 : ℝ)..T, ‖hw E γ v (γ s)‖ with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hT.1 fun s _ => norm_nonneg _
  refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s => √E * (K / 2) * (√2 * (√E₁ * K * I) + ‖hw E γ v (γ s)‖)) hT.1
    (Eventually.of_forall fun s hs => ?_) ((intervalIntegrable_const.add
      (hc.intervalIntegrable _ _)).const_mul _)).trans ?_)
  · have h1 := norm_neg_one_coeff_le hK (isDirDensity_dens E γ v) √E (herglotzCoeff_dens_neg E γ v)
      (Ioc_subset_Icc_self hs)
    rw [abs_of_nonneg (Real.sqrt_nonneg E)] at h1
    have h2 : ‖herglotzCoeff √E (dens E γ v) (-1) (γ s)‖ ≤ √E₁ * K * I := h1.trans (by
      gcongr; exact le_rfl)
    rw [norm_norm, holErr, norm_smul, norm_mul, norm_neg, Complex.norm_conj, norm_div, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg E),
      Complex.norm_ofNat, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (norm_deriv_le_of_lipschitz hK) two_pos.le) (Real.sqrt_nonneg E)) ((norm_sub_le _ _).trans ?_)
      (norm_nonneg _) (by positivity)
    simp only [norm_smul, norm_mul, norm_basisVec, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    gcongr
    rfl
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hc.intervalIntegrable _ _), intervalIntegral.integral_const, ← hI]
    simp only [sub_zero, smul_eq_mul]
    have h : T * (√2 * (√E₁ * K * I)) ≤ 2 * π * (√2 * (√E₁ * K * I)) :=
      mul_le_mul_of_nonneg_right hT.2 (by positivity)
    have h' : 0 ≤ √E * (K / 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left h h']

/-- Coercivity of the monodromy form. -/
theorem coercive (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ)
    (E₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ E₁ → ∀ W, IsTransport γ E W → ∀ v : Ell2,
      3 * (∫ z in Ω, gradSq (hw E γ v) z) - C * E * (∫ z in Ω, ‖hw E γ v z‖ ^ 2) ≤
        -4 * (⟪v, monodromy W v⟫_ℂ).im := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨CT, hCT, hT⟩ := trace_sq_le hb hL hγ
  set C₁ := K / 2 * (√2 * √E₁ * K * (2 * π) + 1) with hC₁
  set C₂ := 8 * π * C₁ ^ 2 * CT with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set η := 1 / (|E₁| * C₂ + 1) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨6 + C₂ * (1 + 1 / η), by positivity, fun E hE hEE₁ W hW v => ?_⟩
  have ha := isDirDensity_dens E γ v
  have h1 := (holVec_energy hb hL hγ hW ha).2
  rw [holVec_dens, Real.sq_sqrt hE.le] at h1
  have h2 := integral_holErr_le hK hEE₁ v ⟨by positivity, le_rfl⟩
  set u := hw E γ v
  have hu : Continuous u := continuous_herglotzCoeff ha.intervalIntegrable _ _
  have hui := (hu.comp hK.continuous).norm
  set I := ∫ s in (0 : ℝ)..(2 * π), ‖u (γ s)‖
  set B := ∫ s in (0 : ℝ)..(2 * π), ‖holErr √E (dens E γ v) γ s‖
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by positivity) fun s _ => norm_nonneg _
  -- Cauchy–Schwarz on the boundary
  have h3 : I ^ 2 ≤ 2 * π * ∫ s in (0 : ℝ)..(2 * π), ‖u (γ s)‖ ^ 2 := by
    have h : 0 ≤ ∫ s in (0 : ℝ)..(2 * π), (2 * π * ‖u (γ s)‖ - I) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun s _ => sq_nonneg _
    have e : ∀ s, (2 * π * ‖u (γ s)‖ - I) ^ 2 =
        (2 * π) ^ 2 * ‖u (γ s)‖ ^ 2 - 2 * (2 * π) * I * ‖u (γ s)‖ + I ^ 2 := fun s => by ring
    simp only [e] at h
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    · have : 0 ≤ 2 * π * (2 * π * (∫ s in (0 : ℝ)..(2 * π), ‖u (γ s)‖ ^ 2) - I ^ 2) := by
        linear_combination h
      linarith [(mul_nonneg_iff_of_pos_left Real.two_pi_pos).1 this]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  obtain ⟨Lu, hLu⟩ := lipschitzWith_herglotzCoeff ha.intervalIntegrable √E 0
  have h4 := hT η hη0 u Lu hLu _ (norm_herglotzCoeff_le √E 0)
  set T := ∫ s in (0 : ℝ)..(2 * π), ‖u (γ s)‖ ^ 2
  set U := ∫ z in Ω, ‖u z‖ ^ 2
  set D := ∫ z in Ω, gradSq u z
  have hU0 : 0 ≤ U := integral_nonneg fun z => by positivity
  have hD0 : 0 ≤ D := integral_nonneg fun z => by unfold gradSq; positivity
  have hi : ∀ m, IntegrableOn (fun z => ‖herglotzCoeff √E (dens E γ v) m z‖ ^ 2) Ω := fun m =>
    integrable_norm_sq_of_bounded hb.measure_lt_top (continuous_herglotzCoeff ha.intervalIntegrable _ m)
      (norm_herglotzCoeff_le _ m)
  have h5 : 4 * D - 6 * E * U ≤ 2 * E * ∫ z in Ω, (‖herglotzCoeff √E (dens E γ v) 1 z‖ ^ 2 +
      2 * ‖herglotzCoeff √E (dens E γ v) (-1) z‖ ^ 2 -
        3 * ‖herglotzCoeff √E (dens E γ v) 0 z‖ ^ 2) := by
    have hg : gradSq u = fun z => E / 2 * (‖herglotzCoeff √E (dens E γ v) 1 z‖ ^ 2 +
        ‖herglotzCoeff √E (dens E γ v) (-1) z‖ ^ 2) := funext fun z => by
      rw [show u = herglotzCoeff √E (dens E γ v) 0 from rfl,
        gradSq_herglotzCoeff ha.intervalIntegrable, Real.sq_sqrt hE.le, zero_add, zero_sub]
    have hgi : IntegrableOn (gradSq u) Ω := hg ▸ ((hi 1).add (hi (-1))).const_mul _
    have hu2 : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω := hi 0
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub
      (hgi.const_mul _) (hu2.const_mul _)]
    refine integral_mono ((hgi.const_mul _).sub (hu2.const_mul _)) ((((hi 1).add
      ((hi (-1)).const_mul 2)).sub ((hi 0).const_mul 3)).const_mul _) fun z => ?_
    have h : 0 ≤ E * ‖herglotzCoeff √E (dens E γ v) (-1) z‖ ^ 2 := by positivity
    have e0 : u z = herglotzCoeff √E (dens E γ v) 0 z := rfl
    simp only [hg, e0]
    linear_combination 2 * h
  have h6 : 4 * B ^ 2 ≤ E * C₂ * ((1 + 1 / η) * U + η * D) := by
    have : B ^ 2 ≤ (√E * C₁ * I) ^ 2 := pow_le_pow_left₀ hB0 h2 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hE.le] at this
    calc 4 * B ^ 2 ≤ 4 * (E * C₁ ^ 2 * (2 * π * T)) := by nlinarith [mul_nonneg hE.le (sq_nonneg C₁)]
      _ ≤ 4 * (E * C₁ ^ 2 * (2 * π * (CT * ((1 + 1 / η) * U + η * D)))) := by gcongr
      _ = _ := by ring
  have h7 : E * C₂ * η ≤ 1 := by
    rw [hη, mul_one_div, div_le_one (by positivity)]
    have : E * C₂ ≤ |E₁| * C₂ := mul_le_mul_of_nonneg_right (hEE₁.trans (le_abs_self _)) hC₂0
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h7 hD0]

/-! ### The waves as elements of `H¹(Ω)` -/

lemma contDiff_hw (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) : ContDiff ℝ 1 (hw E γ v) :=
  contDiff_herglotzCoeff (dens_ii E γ v) _ _

lemma hw_bounded (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) :
    (∃ B, ∀ z, ‖hw E γ v z‖ ≤ B) ∧ ∃ B, ∀ z, ‖fderiv ℝ (hw E γ v) z‖ ≤ B :=
  ⟨⟨_, norm_herglotzCoeff_le _ _⟩, _, norm_fderiv_herglotzCoeff_le (dens_ii E γ v) _ _⟩

lemma memLp_hw (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) :
    MemLp (hw E γ v) 2 (volume.restrict Ω) :=
  memLp_of_continuous_bounded hb (contDiff_hw E γ v).continuous (hw_bounded E γ v).1.choose_spec

lemma memLp_hw_grad (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) (i : Fin 2) :
    MemLp (fun z => fderiv ℝ (hw E γ v) z (coordDir i)) 2 (volume.restrict Ω) :=
  memLp_of_continuous_bounded hb
    (((contDiff_hw E γ v).continuous_fderiv one_ne_zero).clm_apply continuous_const) fun z =>
      (fderiv ℝ (hw E γ v) z).le_of_opNorm_le ((hw_bounded E γ v).2.choose_spec z) _

/-- `hw v` as an element of `L²(Ω)`. -/
def hwL (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) : Ell2 →ₗ[ℂ] L2 Ω where
  toFun v := (memLp_hw hb E γ v).toLp _
  map_add' v w := by simp only [map_add]; exact MemLp.toLp_add _ _
  map_smul' c v := by simp only [map_smul]; exact MemLp.toLp_const_smul _ _

/-- The weak gradient of `hw v`. -/
def hwG (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) (i : Fin 2) : L2 Ω :=
  (memLp_hw_grad hb E γ v i).toLp _

lemma isWeakGradient_hw (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) :
    IsWeakGradient Ω (hwL hb E γ v) (hwG hb E γ v) :=
  isWeakGradient_of_contDiff_one (contDiff_hw E γ v) (memLp_hw hb E γ v) (memLp_hw_grad hb E γ v)

lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
  rw [← integral_norm_sq_toLp]
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with z hz; rw [hz])

lemma sum_norm_sq_hwG (hb : Bornology.IsBounded Ω) (E : ℝ) (γ : ℝ → ℂ) (v : Ell2) :
    ∑ i, ‖hwG hb E γ v i‖ ^ 2 = ∫ z in Ω, gradSq (hw E γ v) z := by
  have h := fun i => (memLp_hw_grad hb E γ v i).integrable_norm_pow two_ne_zero
  simp only [hwG, norm_sq_toLp, Fin.sum_univ_two]
  exact (integral_add (h 0) (h 1)).symm

lemma hwL_injective (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) (h0 : γ 0 ∈ closure Ω) (hE : 0 < E) :
    Function.Injective (hwL hb E γ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set F := fun m => herglotzCoeff √E (dens E γ v) m
  have hc : ∀ m, Continuous (F m) := fun m => continuous_herglotzCoeff (dens_ii E γ v) _ m
  have h1 : ∀ n : ℕ, EqOn (F n) 0 Ω := fun n => by
    induction n with
    | zero =>
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ (hc 0).continuousOn continuousOn_const
      filter_upwards [(memLp_hw hb E γ v).coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.1 hv] with z h1 h2
      exact h1.symm.trans h2
    | succ n ih =>
      intro z hz
      have h2 : ∀ w, fderiv ℝ (F n) z w = 0 := fun w => by
        rw [((ih.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq)]; simp
      have h3 := h2 1
      have h4 := h2 Complex.I
      have hk : (√E : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hE).ne'
      simp only [F, fderiv_herglotzCoeff_apply (dens_ii E γ v), mul_eq_zero, neg_eq_zero,
        div_eq_zero_iff, Complex.I_ne_zero, hk, or_self, OfNat.ofNat_ne_zero, false_or, map_one,
        Complex.conj_I] at h3 h4
      simp only [F, Pi.zero_apply]
      push_cast
      have h5 : Complex.I * (2 * herglotzCoeff √E (dens E γ v) (n + 1) z) = 0 := by
        linear_combination h4 + Complex.I * h3
      simpa using h5
  have h2 : ∀ n : ℕ, F n (γ 0) = 0 := fun n =>
    (h1 n).closure (hc n) continuous_const h0
  rw [← holVec_dens E γ v]
  refine lp.ext (funext fun n => ?_)
  rcases n with _ | n
  · rw [holVec_zero]; simpa using h2 0
  · rw [holVec_succ]; exact h2 (n + 1)

/-! ### Consequences -/

/-- A subspace of `ℓ²` on which the waves have Rayleigh quotient at most `c` bounds `μ_j`. -/
lemma neumannEigenvalue_le_of_waves (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω)
    (h0 : γ 0 ∈ closure Ω) (hE : 0 < E) {c : ℝ} (X : Submodule ℂ Ell2) {j : ℕ}
    (hX : Module.finrank ℂ X = j + 1) (h : ∀ v ∈ X, ∫ z in Ω, gradSq (hw E γ v) z ≤
      c * ∫ z in Ω, ‖hw E γ v z‖ ^ 2) : neumannEigenvalue Ω j ≤ ENNReal.ofReal c := by
  refine iInf₂_le_of_le (X.map (hwL hb E γ)) ((LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (hwL_injective hb hΩ h0 hE) X)).symm.trans hX) (iSup₂_le fun u hu => iSup_le fun hu0 => ?_)
  obtain ⟨v, hv, rfl⟩ := hu
  rw [rayleigh_eq_ofReal hΩ hu0 (isWeakGradient_hw hb E γ v), sum_norm_sq_hwG]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ((h v hv).trans_eq ?_))
  rw [← norm_sq_toLp (memLp_hw hb E γ v)]
  rfl

lemma orthonormal_basisVec : Orthonormal ℂ basisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [basisVec, inner_single, basisVec, lp.single_apply]
  by_cases h : i = j <;> simp [h]

/-- `U_E ≠ 1` for every `E > 0`. -/
theorem monodromy_ne_one (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hE : 0 < E) (hW : IsTransport γ E W) : monodromy W ≠ 1 := fun h => by
  obtain ⟨C, hC, hco⟩ := coercive hb hL hγ E
  have hj : ∀ j, neumannEigenvalue Ω j ≤ ENNReal.ofReal (C * E / 3) := fun j =>
    neumannEigenvalue_le_of_waves hb hL.1.1 (frontier_subset_closure (boundaryParam_mem_frontier hγ 0)) hE
      (Submodule.span ℂ (range fun i : Fin (j + 1) => basisVec i))
      ((finrank_span_eq_card (orthonormal_basisVec.comp _ Fin.val_injective).linearIndependent).trans
        (Fintype.card_fin _)) fun v _ => by
      have h1 := hco E hE le_rfl W hW v
      rw [h, one_apply_eq_self, show (⟪v, v⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) v] at h1
      linarith
  refine infinite_univ ((finite_setOf_neumannEigenvalue_lt hb hL (E := ENNReal.ofReal (C * E / 3 + 1))
    ENNReal.ofReal_ne_top).subset fun j _ => (hj j).trans_lt ?_)
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- On an eigenvector combination, `⟨v, U v⟩ = ∑ |c_k|² e^{i t_k}`. -/
lemma inner_eigen_sum {n : ℕ} {U : Ell2 →L[ℂ] Ell2} {v : Fin n → Ell2} (hv : Orthonormal ℂ v)
    {t : Fin n → ℝ} (hU : ∀ k, U (v k) = Complex.exp (t k * Complex.I) • v k) (c : Fin n → ℂ) :
    (⟪∑ k, c k • v k, U (∑ k, c k • v k)⟫_ℂ).im = ∑ k, ‖c k‖ ^ 2 * Real.sin (t k) := by
  simp only [map_sum, map_smul, hU, smul_smul]
  rw [hv.inner_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

lemma sin_pos_of_cot_half_pos {t : ℝ} (ht : 0 < t ∧ t < 2 * π) (h : 0 < Real.cot (t / 2)) :
    0 < Real.sin t := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2])
  rw [Real.cot_eq_cos_div_sin, lt_div_iff₀ h1, zero_mul] at h
  rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
  positivity

/-- At small energies at most one eigenvalue of `U_E` lies on the open upper half circle. -/
theorem small_energy_cayley_rank_bound (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) :
    ∃ δ > 0, ∀ E, 0 < E → E < δ → CayleyRankBound (monodromyAt γ E) 0 1 := by
  obtain ⟨C, hC, hco⟩ := coercive hb hL hγ 1
  obtain ⟨P, hP, hPo⟩ := poincare_C1 hb hL
  obtain ⟨K, hK⟩ := hγ.lipschitz
  refine ⟨min 1 (1 / (C * P + 1)), by positivity, fun E hE hEδ n v t hv ht hU hcot => ?_⟩
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  rw [monodromyAt_eq hK hW] at hU
  by_contra! hn
  -- a combination of the eigenvectors whose wave has mean zero
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := meanFunctional Ω ∘ₗ hwL hb E γ ∘ₗ Fintype.linearCombination ℂ v) (by simpa using hn))
  set x := ∑ k, c k • v k with hx
  have hmean : ∫ z in Ω, hw E γ x z = 0 := by
    rw [← show meanFunctional Ω (hwL hb E γ x) = 0 by
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Fintype.linearCombination_apply] using hc]
    exact integral_congr_ae (memLp_hw hb E γ x).coeFn_toLp.symm
  have h1 := hco E hE (hEδ.le.trans (min_le_left _ _)) W hW x
  rw [hx, inner_eigen_sum hv hU, ← hx] at h1
  have h2 := hPo _ (contDiff_hw E γ x) (hw_bounded E γ x).1 (hw_bounded E γ x).2 hmean
  have h3 : 0 ≤ ∑ k, ‖c k‖ ^ 2 * Real.sin (t k) := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (sin_pos_of_cot_half_pos (ht k) (hcot k)).le
  have h4 : C * P * E < 1 := by
    have := hEδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hD0 : 0 ≤ ∫ z in Ω, gradSq (hw E γ x) z :=
    integral_nonneg fun z => by unfold gradSq; positivity
  have h5 : ∫ z in Ω, ‖hw E γ x z‖ ^ 2 ≤ 0 := by
    have : C * E * (∫ z in Ω, ‖hw E γ x z‖ ^ 2) ≤ C * E * (P * ∫ z in Ω, gradSq (hw E γ x) z) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have : (∫ z in Ω, gradSq (hw E γ x) z) ≤ 0 := by nlinarith
    exact h2.trans (mul_nonpos_of_nonneg_of_nonpos hP.le this)
  rw [← norm_sq_toLp (memLp_hw hb E γ x)] at h5
  have h6 : hwL hb E γ x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (h5.antisymm (sq_nonneg _)))
  have h7 := hwL_injective hb hL.1.1 (frontier_subset_closure (boundaryParam_mem_frontier hγ 0)) hE
    (h6.trans (map_zero _).symm)
  exact hc0 (funext (Fintype.linearIndependent_iff.1 hv.linearIndependent c h7))

end PolyaNeumann
end
