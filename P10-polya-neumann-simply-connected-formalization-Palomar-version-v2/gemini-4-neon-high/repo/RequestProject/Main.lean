module

public import RequestProject.Poincare
public import RequestProject.Finite
public import RequestProject.Transport
public import RequestProject.Unitarity
public import RequestProject.CurveContinuity
public import RequestProject.AreaTrace
public import RequestProject.Driven
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import RequestProject.Phase
public import RequestProject.Transmutation
public import RequestProject.CutCorrection
public import RequestProject.Reparam
public import RequestProject.BoundaryOrigin
public import RequestProject.PeriodicForm
public import RequestProject.Coercivity
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Tactic
public import RequestProject.FiniteRankCompletion
public import RequestProject.RankBound
public import RequestProject.Approximation
public import RequestProject.ArcLength
public import RequestProject.NeumannEigenspace
public import RequestProject.MonodromyCompact
public import RequestProject.PhaseCount
public import RequestProject.PhaseInduction
public import RequestProject.TraceBound
public import RequestProject.SmallEnergy
public import RequestProject.CutTrace
public import RequestProject.ExteriorConnected
public import RequestProject.Pullback
public import RequestProject.FixedSpace
public import RequestProject.HerglotzForm
public import RequestProject.BoundaryConnected
public import RequestProject.BallZarnescu
public import RequestProject.Reconstruction
public import RequestProject.SmallEnergyCore
public import RequestProject.NeumannMultiplicity
public import RequestProject.OriginalSmoothCayleyBound

@[expose] public section

open scoped Real ComplexConjugate
open MeasureTheory Filter Topology

noncomputable section

namespace PolyaNeumann

private lemma exists_boundaryParam {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ γ : ℝ → ℂ, IsBoundaryParam Ω γ := by
  obtain ⟨γ, ⟨K, hK⟩, hper, hinj, him⟩ :=
    exists_jordanParam_of_isPreconnected_frontier hb hL
      (isPreconnected_frontier_of_simplyConnected hb hL hsc)
  have hcc : IsConnected (closure Ω)ᶜ :=
    isConnected_compl_closure_of_frontier hb hL (him ▸ isPreconnected_Icc.image γ hK.continuous.continuousOn)
  obtain ⟨σ, hσ, hin, hout⟩ := windingNumber_pm_one_of_jordan hb hL hK hper hinj him hcc
  have harea : |∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ θ| = 2 * (volume Ω).toReal := by
    rw [integral_signedAreaDensity_of_winding hL.1.1 hb hK him σ hin hout, abs_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨γ1, ⟨K1, hK1⟩, hper1, hinj1, him1, ⟨c, hc, hspeed⟩, harea1, -⟩ :=
    exists_constSpeed_reparam hK hper hinj
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 2 * (volume Ω).toReal)).mp harea with hpos | hneg
  · exact ⟨γ1, ⟨⟨K1, hK1⟩, hper1, hinj1, him1.trans him, ⟨c, hc, hspeed⟩, harea1.trans hpos⟩⟩
  · obtain ⟨γ2, hK2, hper2, hinj2, him2, hspeed2, harea2⟩ :=
      exists_reverse_param hK1 hper1 hinj1 hspeed
    exact ⟨γ2, ⟨⟨K1, hK2⟩, hper2, hinj2, him2.trans (him1.trans him), ⟨c, hc, hspeed2⟩,
      show ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ2 θ = _ by rw [harea2, harea1, hneg, neg_neg]⟩⟩

private lemma monodromy_ne_one {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ) (hE : 0 < E)
    (W : ℝ → Ell2 →L[ℂ] Ell2) (hW : IsTransport γ E W) : monodromy W ≠ 1 := by
  intro h
  obtain ⟨T, hT⟩ := fixedSpace_to_neumannEigenspace_of_reconstruction hγ hE hW
    (neumann_reconstruction_of_compatible hb hL hγ hE)
  have := finiteDimensional_neumannEigenspace hb hL E
  have hV : W (2 * π) = 1 := by
    simpa [monodromy, ← ContinuousLinearMap.star_eq_adjoint] using
      congrArg ContinuousLinearMap.adjoint h
  have hfin : FiniteDimensional ℂ
      (LinearMap.ker ((W (2 * π) - 1 : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2)) :=
    Module.Finite.of_injective T hT
  rw [hV, sub_self, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero] at hfin
  have := LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := Ell2))
  have horth : Orthonormal ℂ basisVec := by
    rw [orthonormal_iff_ite]
    intro i j; by_cases hij : i = j <;> simp [basisVec, lp.inner_single_left, lp.single_apply, hij]
  have := horth.linearIndependent.finite
  exact not_finite ℕ

private lemma count_lhs_eq_ofReal {Ω : Set ℂ} (hvol : volume Ω ≠ ⊤) {E : ℝ} (hE : 0 ≤ E)
    (U : Ell2 →L[ℂ] Ell2) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) + ENNReal.ofReal (‖U - 1‖ / (2 * π)) =
      ENNReal.ofReal ((volume Ω).toReal * E / (4 * π) + ‖U - 1‖ / (2 * π)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 4 * π),
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 * π),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvol]

private lemma uniform_cayley_rank_bound {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (E₀ : ℝ) (hE₀ : 0 < E₀) (m : ℕ)
    (hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E₀}.encard = m) :
    ∃ A a : ℝ, 0 < a ∧ ∀ E, 0 < E → |E - E₀| < a →
      (∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) →
      CayleyRankBound (monodromyAt γ E) A m := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨W₀, hW₀⟩ := transport_exists_of_lipschitz γ hK E₀
  exact uniform_cayley_rank_bound_of_original_smooth_domain hb hS hsc hγ E₀ hE₀ m hm
    (monodromyAt_eq hK hW₀ ▸ monodromy_ne_one hb hS.isLipschitzDomain hγ E₀ hE₀ W₀ hW₀)

private lemma cutPhaseCount_const {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 2 * π) (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hcut : ∀ E ∈ Set.Icc E₁ E₂, Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ E)) :
    cutPhaseCount Ω γ ε E₂ = cutPhaseCount Ω γ ε E₁ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have h := cutPhaseSum_monodromyAt_sub' hK hclosed hε0 hε E₁ E₂ h1 h12 hcut
  rw [integral_areaDensity_eq hK hclosed] at h
  have ha : ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ θ = 2 * (volume Ω).toReal := hγ.area
  rw [ha] at h
  unfold cutPhaseCount
  rw [div_left_inj' (by positivity)]
  linarith

private lemma phase_summable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    Summable (phaseTerm (monodromyAt γ E)) := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  have hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E}.encard = ((0 : ℕ) : ℕ∞) := by
    rw [Nat.cast_zero, Set.encard_eq_zero]
    exact Set.eq_empty_of_forall_notMem fun i hi => hnr i hi
  obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hS hsc hγ E hE 0 hm
  have hA' : ∀ t : ℝ, 0 < t → t < 2 * π → ∀ v : Ell2, v ≠ 0 →
      monodromyAt γ E v = Complex.exp (t * Complex.I) • v → Real.cot (t / 2) ≤ A :=
    fun _ ht0 ht _ hv hUv => (hA E hE (by simpa using ha) hnr).cot_le ht0 ht hv hUv
  rw [monodromyAt_eq hK hW] at hA' ⊢
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  have hsum := summable_eigenMult_monodromy hK hclosed hE.le hW
  exact summable_phaseTerm_of_upper_finite hUunit
    (upper_eigen_finite_of_cot_bound hUunit
      (isCompactOperator_monodromy_sub_one hK hclosed hE.le hW) hsum A hA') hsum

private lemma phaseCount_initial {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) :
    ∃ δ > 0, ∀ E, 0 < E → E < δ → phaseCount Ω γ E = 1 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨Cq, hCq0, hT⟩ := exists_linear_traceBound_monodromyAt hK hclosed
  obtain ⟨δr, hδr, hA⟩ := small_energy_herglotz_bound' hb hS.isLipschitzDomain hγ
  have hrank : ∀ E, 0 < E → E < δr → CayleyRankBound (monodromyAt γ E) 0 1 := fun E hE hEδ => by
    obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
    obtain ⟨L, hL⟩ := hA E hE hEδ W hW
    rw [monodromyAt_eq hK hW]
    exact cayleyRankBound_of_herglotzForm_bound hK hclosed hW 0 0 le_rfl L
      (fun a ha hLa => by simpa using hL a ha hLa)
  set v := (volume Ω).toReal
  have hvpos : 0 < v := ENNReal.toReal_pos
    (hS.1.1.measure_pos volume hS.1.2.nonempty).ne' hb.measure_lt_top.ne
  set δ := min δr (1 / (Cq + 1))
  have hcut : ∀ E, 0 < E → E < δ →
      Complex.exp (π * Complex.I) ∉ spectrum ℂ (monodromyAt γ E) := by
    intro E hE hEδ hmem
    rw [Complex.exp_pi_mul_I] at hmem
    obtain ⟨w, hw0, hw⟩ := exists_eigen_of_mem_spectrum
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) hmem (by norm_num)
    have h1 : E < 1 / (Cq + 1) := hEδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    exact not_eigen_neg_one_of_traceBound (monodromyAt_mem_unitary hK E)
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) (hT E hE.le)
      (by nlinarith) hw0 hw
  set c := (v / 2 + π / 2 * Cq) / (2 * π)
  have hJ0 : ∀ E, 0 < E → E < δ → cutPhaseCount Ω γ π E = 0 := by
    intro E hE hEδ
    have hev : ∀ᶠ F in 𝓝[>] (0 : ℝ), |cutPhaseCount Ω γ π E| ≤ c * F := by
      filter_upwards [Ioo_mem_nhdsGT hE] with F hF
      rw [cutPhaseCount_const hγ Real.pi_pos (by linarith [Real.pi_pos]) F E hF.1 hF.2.le
        (fun G hG => hcut G (hF.1.trans_le hG.1) (hG.2.trans_lt hEδ))]
      obtain ⟨-, hP⟩ := cutPhaseSum_pi_bound (monodromyAt_mem_unitary hK F)
        (isCompactOperator_monodromyAt_sub_one hK hclosed hF.1.le) (hT F hF.1.le)
      rw [cutPhaseCount, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      have h1 : |v * F / 2 - cutPhaseSum π (monodromyAt γ F)| ≤ v * F / 2 + π / 2 * (Cq * F) := by
        have := abs_sub (v * F / 2) (cutPhaseSum π (monodromyAt γ F))
        rw [abs_of_pos (div_pos (mul_pos hvpos hF.1) two_pos)] at this
        linarith
      calc _ ≤ v * F / 2 + π / 2 * (Cq * F) := h1
        _ = c * F * (2 * π) := by dsimp [c]; field_simp
    have hlim : Tendsto (fun F : ℝ => c * F) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ)).const_mul c).mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.mp (ge_of_tendsto hlim hev)
  refine ⟨δ, lt_min hδr (by positivity), fun E hE hEδ => ?_⟩
  set U := monodromyAt γ E
  have hUu := monodromyAt_mem_unitary hK E
  have hUc := isCompactOperator_monodromyAt_sub_one hK hclosed hE.le
  obtain ⟨hsa, hle⟩ := arcCount_le (ε := π) (A := 0) hUu hUc (by linarith [Real.pi_pos])
    (fun t ht0 htπ => by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (hrank E hE (hEδ.trans_le (min_le_left _ _)))
  obtain ⟨hcs, -⟩ := cutPhaseSum_pi_bound hUu hUc (hT E hE.le)
  have hps : Summable (phaseTerm U) := by
    have : phaseTerm U = fun z => cutPhaseTerm π U z - 2 * π * arcTerm π U z := by
      funext z; rw [cutPhaseTerm_eq]; ring
    exact this ▸ hcs.sub (hsa.mul_left _)
  have hJ := hJ0 E hE hEδ
  have hM : phaseCount Ω γ E = cutPhaseCount Ω γ π E + arcCount π U := by
    rw [phaseCount, cutPhaseCount, cutPhaseSum_eq_add hps hsa]; field_simp; ring
  have hP : cutPhaseSum π U = v * E / 2 := by
    rw [cutPhaseCount, div_eq_zero_iff] at hJ
    rcases hJ with h | h <;> linarith [Real.pi_pos]
  have hge : 1 ≤ arcCount π U := by
    by_contra hlt
    have hall : ∀ z, arcTerm π U z = 0 := fun z => by
      by_contra hz
      have h1 : 1 ≤ arcTerm π U z := by
        unfold arcTerm at hz ⊢; split_ifs at hz ⊢ with h
        · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hz)
        · exact absurd rfl hz
      exact hlt (h1.trans (hsa.le_tsum z fun _ _ => arcTerm_nonneg π U _))
    have hnp : cutPhaseSum π U ≤ 0 := tsum_nonpos fun z => by
      rw [cutPhaseTerm_eq, hall z, mul_zero, add_zero, phaseTerm]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (argNeg_nonpos _)
    linarith [show (0 : ℝ) < v * E / 2 by positivity]
  rw [hM, hJ, zero_add]
  exact le_antisymm (by exact_mod_cast hle) hge

private lemma phaseCount_const {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E₁ E₂ : ℝ)
    (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hno : ∀ j, ∀ E ∈ Set.Icc E₁ E₂, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    phaseCount Ω γ E₂ = phaseCount Ω γ E₁ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hloc : ∀ E₀ ∈ Set.Icc E₁ E₂, ∃ a > 0, ∀ E ∈ Set.Icc E₁ E₂, ∀ E' ∈ Set.Icc E₁ E₂,
      |E - E₀| < a → |E' - E₀| < a → E ≤ E' → phaseCount Ω γ E' = phaseCount Ω γ E := by
    intro E₀ hE₀
    have hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E₀}.encard = ((0 : ℕ) : ℕ∞) := by
      rw [Nat.cast_zero, Set.encard_eq_zero]
      exact Set.eq_empty_of_forall_notMem fun i hi => hno i E₀ hE₀ hi
    obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hS hsc hγ E₀ (h1.trans_le hE₀.1) 0 hm
    obtain ⟨ε, hε0, hεπ, hεA⟩ := exists_cot_half_gt A
    have hnoarc : ∀ E ∈ Set.Icc E₁ E₂, |E - E₀| < a → ∀ t, 0 < t → t ≤ ε → ∀ v : Ell2,
        v ≠ 0 → monodromyAt γ E v ≠ Complex.exp (t * Complex.I) • v := fun E hE hEa =>
      (hA E (h1.trans_le hE.1) hEa (fun j => hno j E hE)).no_arc_eigen hεπ hεA
    have hJ : ∀ E ∈ Set.Icc E₁ E₂, |E - E₀| < a → phaseCount Ω γ E = cutPhaseCount Ω γ ε E :=
      fun E hE hEa => by
        rw [phaseCount, cutPhaseCount, cutPhaseSum_eq_phaseSum (monodromyAt_mem_unitary hK E)
          (isCompactOperator_monodromyAt_sub_one hK hclosed (h1.trans_le hE.1).le)
          (fun t ht0 htε => hnoarc E hE hEa t ht0 htε.le)]
    refine ⟨a, ha, fun E hE E' hE' hEa hE'a hEE' => ?_⟩
    rw [hJ E hE hEa, hJ E' hE' hE'a]
    refine cutPhaseCount_const hγ hε0 (by linarith [Real.pi_pos]) E E' (h1.trans_le hE.1) hEE'
      fun F hF => exp_mul_I_notMem_spectrum
        (isCompactOperator_monodromyAt_sub_one hK hclosed (h1.trans_le (hE.1.trans hF.1)).le)
        hε0 hεπ fun v hv => hnoarc F ⟨hE.1.trans hF.1, hF.2.trans hE'.2⟩
          (by rw [abs_lt] at hEa hE'a ⊢; constructor <;> linarith [hF.1, hF.2]) ε hε0 le_rfl v hv
  have hf : IsLocallyConstant (fun E : Set.Icc E₁ E₂ => phaseCount Ω γ E) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨a, ha, hx⟩ := hloc x x.2
    filter_upwards [Metric.ball_mem_nhds x ha] with y hy
    have hy' : |(y : ℝ) - x| < a := by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
    have hx0 : |(x : ℝ) - x| < a := by simpa using ha
    rcases le_total (y : ℝ) x with h | h
    · exact (hx y y.2 x x.2 hy' hx0 h).symm
    · exact hx x x.2 y y.2 hx0 hy' h
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := E₁) (b := E₂))
  exact hf.apply_eq_of_preconnectedSpace ⟨E₂, h12, le_rfl⟩ ⟨E₁, le_rfl, h12⟩

private lemma phaseCount_jump {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (j : ℕ)
    (hj : 0 < neumannEigenvalue Ω j) (m : ℕ)
    (hm : {i | neumannEigenvalue Ω i = neumannEigenvalue Ω j}.encard = m) :
    ∃ δ > 0, ∀ E₁ E₂, 0 < E₁ → (neumannEigenvalue Ω j).toReal - δ < E₁ →
      E₁ < (neumannEigenvalue Ω j).toReal → (neumannEigenvalue Ω j).toReal < E₂ →
      E₂ < (neumannEigenvalue Ω j).toReal + δ →
      (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E₁) →
      (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E₂) →
      phaseCount Ω γ E₂ ≤ phaseCount Ω γ E₁ + m := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hfin := (neumannEigenvalue_lt_top_of_isOpen hS.1.1 hS.1.2.nonempty j).ne
  set μ := (neumannEigenvalue Ω j).toReal
  have hμ0 : 0 < μ := ENNReal.toReal_pos hj.ne' hfin
  obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hS hsc hγ μ hμ0 m
    (by rwa [ENNReal.ofReal_toReal hfin])
  obtain ⟨ε₀, hε₀, hε₀π, hε₀A⟩ := exists_cot_half_gt A
  set S : Set ℝ := {t | t ∈ Set.Ioo 0 ε₀ ∧ ∃ v : Ell2, v ≠ 0 ∧
    monodromyAt γ μ v = Complex.exp (t * Complex.I) • v}
  have hS_count : S.Countable := by
    obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK μ
    have hsum := summable_eigenMult_monodromy hK hclosed hμ0.le hW
    rw [← monodromyAt_eq hK hW] at hsum
    refine Set.MapsTo.countable_of_injOn (f := fun t : ℝ => Complex.exp (t * Complex.I))
      (t := Subtype.val '' Function.support
        (fun z : {z : ℂ // z ≠ 1} => (eigenMult (monodromyAt γ μ) z : ℝ) * ‖(z : ℂ) - 1‖))
      ?_ ?_ (hsum.countable_support.image _)
    · rintro t ⟨⟨ht0, htε⟩, v, hv0, hv⟩
      have hne : Complex.exp (t * Complex.I) ≠ 1 := fun h1 => by
        have := congrArg Complex.im h1
        rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
        linarith [Real.sin_pos_of_pos_of_lt_pi ht0 (htε.trans hε₀π)]
      refine ⟨⟨_, hne⟩, ?_, rfl⟩
      have := finiteDimensional_eigenspace
        (isCompactOperator_monodromyAt_sub_one hK hclosed hμ0.le) hne
      have hpos : 0 < eigenMult (monodromyAt γ μ) (Complex.exp (t * Complex.I)) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩, fun h => hv0 (by simpa using h)⟩
      exact (mul_pos (by exact_mod_cast hpos) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne'
    · intro s hs t ht hst
      have := congrArg Complex.arg hst
      simp only at this
      rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr,
        (toIocMod_eq_self _).mpr] at this
      all_goals constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  obtain ⟨ε, ⟨hε0, hεε₀⟩, hεS⟩ : (Set.Ioo 0 ε₀ \ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have h0 := measure_mono_null hne (hS_count.measure_zero volume)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hεπ : ε < π := hεε₀.trans hε₀π
  have hεA : A < Real.cot (ε / 2) := lt_of_lt_of_le hε₀A (cot_half_le_cot_half hε0 hεε₀.le hε₀π)
  have hspecμ := exp_mul_I_notMem_spectrum
    (isCompactOperator_monodromyAt_sub_one hK hclosed hμ0.le) hε0 hεπ
    (fun v hv h => hεS ⟨⟨hε0, hεε₀⟩, v, hv, h⟩)
  rw [spectrum.mem_iff, not_not] at hspecμ
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.sub (continuousAt_monodromyAt hK hclosed hμ0)).preimage_mem_nhds
      (Units.isOpen.mem_nhds hspecμ))
  refine ⟨min a δ₁, lt_min ha hδ₁, fun E₁ E₂ hE₁0 hE₁lo hE₁hi hE₂lo hE₂hi hnr₁ hnr₂ => ?_⟩
  have hJ := cutPhaseCount_const hγ hε0 (by linarith [Real.pi_pos]) E₁ E₂ hE₁0 (by linarith)
    fun E hE => by
      have := hball (show E ∈ Metric.ball μ δ₁ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right a δ₁, hE.1, hE.2])
      rwa [spectrum.mem_iff, not_not]
  have hdec : ∀ E, 0 < E → |E - μ| < a → (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E) →
      phaseCount Ω γ E = cutPhaseCount Ω γ ε E + arcCount ε (monodromyAt γ E) ∧
        arcCount ε (monodromyAt γ E) ≤ m := fun E hE hEa hnr => by
    obtain ⟨hsa, hle⟩ := arcCount_le (monodromyAt_mem_unitary hK E)
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) (by linarith [Real.pi_pos])
      (fun t ht0 htε => lt_of_lt_of_le hεA (cot_half_le_cot_half ht0 htε.le hεπ))
      (hA E hE hEa hnr)
    refine ⟨?_, hle⟩
    rw [phaseCount, cutPhaseCount, cutPhaseSum_eq_add (phase_summable hb hS hsc hγ E hE hnr) hsa]
    have := Real.pi_pos; field_simp; ring
  obtain ⟨h1eq, -⟩ := hdec E₁ hE₁0
    (by rw [abs_lt]; constructor <;> linarith [min_le_left a δ₁]) hnr₁
  obtain ⟨h2eq, h2le⟩ := hdec E₂ (by linarith)
    (by rw [abs_lt]; constructor <;> linarith [min_le_left a δ₁]) hnr₂
  rw [h1eq, h2eq, hJ]
  linarith [arcCount_nonneg ε (monodromyAt γ E₁)]

private lemma smooth_count_nonresonant {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (E : ℝ) (hE : 0 < E)
    (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) (W : ℝ → Ell2 →L[ℂ] Ell2)
    (hW : IsTransport γ E W) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) +
        ENNReal.ofReal (‖monodromy W - 1‖ / (2 * π)) ≤
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  have hM : ENNReal.ofReal (phaseCount Ω γ E) ≤ (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
    have hfin : ∀ j, neumannEigenvalue Ω j ≠ ⊤ := fun j =>
      (neumannEigenvalue_lt_top_of_isOpen hS.1.1 hS.1.2.nonempty j).ne
    set lam : ℕ → ℝ := fun j => (neumannEigenvalue Ω j).toReal
    have hμ : ∀ j, neumannEigenvalue Ω j = ENNReal.ofReal (lam j) := fun j =>
      (ENNReal.ofReal_toReal (hfin j)).symm
    have hne : ∀ j (t : ℝ), 0 ≤ t → (neumannEigenvalue Ω j ≠ ENNReal.ofReal t ↔ lam j ≠ t) :=
      fun j t ht => by rw [hμ j, ne_eq, ne_eq, ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg ht]
    have hcount : neumannCount Ω (ENNReal.ofReal E) = {j | lam j < E}.encard := by
      rw [neumannCount]; congr 1; ext j; simp only [Set.mem_ofPred_eq]; rw [hμ j, ENNReal.ofReal_lt_ofReal_iff hE]
    by_cases hinf : {j | lam j < E}.Finite
    swap
    · rw [hcount, Set.encard_eq_top_iff.mpr hinf, ENat.toENNReal_top]; exact le_top
    have key := phase_le_count_of_jumps lam
      (by simp [lam, neumannEigenvalue_zero Ω hS.1.1 hS.1.2.nonempty hb]) (phaseCount Ω γ)
      (by obtain ⟨δ, hδ, h⟩ := phaseCount_initial hb hS hγ
          exact ⟨δ, hδ, fun E hE hEδ _ => (h E hE hEδ).le⟩)
      (fun E₁ E₂ h1 h12 hno => (phaseCount_const hb hS hsc hγ E₁ E₂ h1 h12 fun j t ht => by
        rw [hne j t (h1.le.trans ht.1)]; rintro rfl; exact hno j ht).le)
      (fun j hj m hm => by
        have hset : {i | neumannEigenvalue Ω i = neumannEigenvalue Ω j} = {i | lam i = lam j} := by
          ext i; exact (ENNReal.toReal_eq_toReal_iff' (hfin i) (hfin j)).symm
        obtain ⟨δ, hδ, h⟩ := phaseCount_jump hb hS hsc hγ j
          (hμ j ▸ ENNReal.ofReal_pos.mpr hj) m (hset ▸ hm)
        exact ⟨δ, hδ, fun E₁ E₂ h1 h2 h3 h4 h5 h6 h7 => h E₁ E₂ h1 h2 h3 h4 h5
          (fun i => (hne i E₁ h1.le).mpr (h6 i))
          (fun i => (hne i E₂ (h1.trans (h3.trans h4)).le).mpr (h7 i))⟩)
      E hE (fun j => (hne j E hE.le).mp (hnr j)) hinf
    rw [hcount, ← hinf.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal key
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  have hcomp := isCompactOperator_monodromy_sub_one hK hclosed hE.le hW
  have hs := phase_summable hb hS hsc hγ E hE hnr
  rw [monodromyAt_eq hK hW] at hs
  obtain ⟨ι, z, hz, h1, hall, hsum, htsum⟩ := exists_eigen_family hUunit hcomp hs
  rw [phaseCount, monodromyAt_eq hK hW, ← htsum] at hM
  have hr : ‖monodromy W - 1‖ = 0 ∨ ∃ j, ‖z j - 1‖ = ‖monodromy W - 1‖ := by
    by_cases hU1 : monodromy W = 1
    · left; simp [hU1]
    · right
      obtain ⟨c, v, hv0, hv, hc1, hcn⟩ := exists_eigenvalue_norm_sub_one hUunit hcomp hU1
      obtain ⟨i, rfl⟩ := hall c v hv0 hv hc1
      exact ⟨i, hcn⟩
  rw [count_lhs_eq_ofReal hb.measure_lt_top.ne hE.le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hM
  rw [mul_comm (volume Ω).toReal E]
  exact phase_integer_ge hz h1 hsum E (volume Ω).toReal _ hr

private lemma smooth_eigen {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω)
    (hsc : SimplyConnectedSpace Ω) {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (j : ℕ)
    (hj : 1 ≤ j) (W : ℝ → Ell2 →L[ℂ] Ell2)
    (hW : IsTransport γ (neumannEigenvalue Ω j).toReal W) :
    volume Ω * neumannEigenvalue Ω j + ENNReal.ofReal (2 * ‖monodromy W - 1‖) ≤
      ENNReal.ofReal (4 * π * j) := by
  classical
  have hL := hS.isLipschitzDomain
  have hfin := (neumannEigenvalue_lt_top_of_isOpen hS.1.1 hS.1.2.nonempty j).ne
  set E := (neumannEigenvalue Ω j).toReal
  have hE : 0 < E := ENNReal.toReal_pos (neumannEigenvalue_pos hb hL j hj).ne' hfin
  have hscount : volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) +
      ENNReal.ofReal (‖monodromy W - 1‖ / (2 * π)) ≤
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
    obtain ⟨K, hK⟩ := hγ.lipschitz
    have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
    choose Ws hWs using fun E' : ℝ => transport_exists_of_lipschitz γ hK E'
    have hWE : monodromy (Ws E) = monodromy W := by
      unfold monodromy
      rw [transport_unique_of_lipschitz γ hK E (hWs E) hW ⟨by positivity, le_rfl⟩]
    set N := neumannCount Ω (ENNReal.ofReal E)
    by_cases hN : N = ⊤
    · rw [hN, ENat.toENNReal_top]; exact le_top
    set T := {j : ℕ | neumannEigenvalue Ω j < ENNReal.ofReal E}
    have hT : T.Finite := Set.encard_ne_top_iff.mp hN
    have hN' : (N : ENNReal) ≠ ⊤ := by simpa using hN
    have hvol : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
    set g : ℝ → ℝ := fun E' => (volume Ω).toReal * E' / (4 * π) +
      ‖monodromy (Ws E') - 1‖ / (2 * π)
    have hev2 : ∀ᶠ E' in 𝓝[<] E, ∀ j ∈ T, (neumannEigenvalue Ω j).toReal < E' :=
      hT.eventually_all.mpr fun j hj => by
        have hlt : (neumannEigenvalue Ω j).toReal < E :=
          ((ENNReal.toReal_lt_toReal (ne_top_of_lt hj) ENNReal.ofReal_ne_top).mpr hj).trans_le
            (by rw [ENNReal.toReal_ofReal hE.le])
        exact Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) fun _ hx => hx.1
    have hev : ∀ᶠ E' in 𝓝[<] E, g E' ≤ (N : ENNReal).toReal := by
      filter_upwards [Ioo_mem_nhdsLT hE, hev2] with E' hE' hT'
      have hlt : ENNReal.ofReal E' < ENNReal.ofReal E :=
        (ENNReal.ofReal_lt_ofReal_iff hE).mpr hE'.2
      have hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E' := fun j hj => by
        have := hT' j (show neumannEigenvalue Ω j < _ by rw [hj]; exact hlt)
        rw [hj, ENNReal.toReal_ofReal hE'.1.le] at this
        exact lt_irrefl _ this
      have hcount : neumannCount Ω (ENNReal.ofReal E') = N := by
        dsimp [N, neumannCount]; congr 1; ext j; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.trans hlt, fun h => by
          rw [← ENNReal.ofReal_toReal (ne_top_of_lt h)]
          exact (ENNReal.ofReal_lt_ofReal_iff hE'.1).mpr (hT' j h)⟩
      have h := smooth_count_nonresonant hb hS hsc hγ E' hE'.1 hnr (Ws E') (hWs E')
      rw [hcount, count_lhs_eq_ofReal hvol hE'.1.le] at h
      exact (ENNReal.ofReal_le_iff_le_toReal hN').mp h
    have hcont : ContinuousAt g E :=
      ((continuous_const.mul continuous_id).div_const _).continuousAt.add
        ((((hasDerivAt_monodromy_energy hK hclosed hWs hE).continuousAt.sub
          continuousAt_const).norm).div_const _)
    rw [count_lhs_eq_ofReal hvol hE.le, ← hWE]
    exact (ENNReal.ofReal_le_iff_le_toReal hN').mpr
      (le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev)
  rw [ENNReal.ofReal_toReal hfin] at hscount
  have hc : ((neumannCount Ω (neumannEigenvalue Ω j) : ℕ∞) : ENNReal) ≤ (j : ENNReal) := by
    simpa [neumannCount] using ENat.toENNReal_le.mpr
      (encard_lt_le_of_monotone _ (neumannEigenvalue_monotone Ω) j)
  have h3 := mul_le_mul_left (hscount.trans hc) (ENNReal.ofReal (4 * π))
  rw [add_mul, ENNReal.div_mul_cancel (by simp [Real.pi_pos.not_ge]) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)] at h3
  convert h3 using 2
  · congr 1; field_simp; ring
  · rw [mul_comm (j : ENNReal), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- **Theorem 10.16 (strict Neumann Pólya inequality).** For every bounded simply connected
Lipschitz domain `Ω ⊂ ℝ²` and every integer `j ≥ 1`, `|Ω| μ_j(Ω) < 4π j`. -/
theorem strict_neumann_polya (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    volume Ω * neumannEigenvalue Ω j < ENNReal.ofReal (4 * π * j) := by
  have hΩo : IsOpen Ω := hL.1.1
  have hfin := (neumannEigenvalue_lt_top_of_isOpen hΩo hL.1.2.nonempty j).ne
  have hE : 0 < (neumannEigenvalue Ω j).toReal :=
    ENNReal.toReal_pos (neumannEigenvalue_pos hb hL j hj).ne' hfin
  obtain ⟨γ, hγ⟩ := exists_boundaryParam hb hL hsc
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hKγ (neumannEigenvalue Ω j).toReal
  obtain ⟨A⟩ := exists_ballZarnescu hb hL
  obtain ⟨formQ, hmin, hQ, hlim⟩ := exists_pullbackForms hb hL A
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_boundaryParam_ballZarnescu hb hL hγ A)
  choose γ' hγ' τ hτm hτL hτ0 hτ2 hτc using fun n => hN (n + N) (Nat.le_add_left N n)
  have hfr : ∀ θ, γ θ ∈ closure Ω := fun θ => by
    have h1 : γ θ ∈ γ '' Set.Icc 0 (0 + 2 * π) := by
      rw [hγ.periodic.image_Icc Real.two_pi_pos]; exact Set.mem_range_self θ
    rw [zero_add, hγ.image] at h1
    exact frontier_subset_closure h1
  set dom : ℕ → Set ℂ := fun n => A.map (n + N) '' Ω
  set curve : ℕ → ℝ → ℂ := fun n => A.map (n + N) ∘ γ
  set density : ℕ → ℂ → ℝ := fun n w => |(fderiv ℝ (A.map (n + N)) w).det|
  have hcl : ∀ n, LipschitzWith (A.lip * Kγ) (curve n) := fun n =>
    lipschitzOnWith_univ.mp ((A.lipschitz (n + N)).comp (hKγ.lipschitzOnWith (s := Set.univ))
      fun θ _ => hfr θ)
  have hmeas : ∀ n, AEStronglyMeasurable (density n) volume := fun n =>
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).measurable.comp
      (measurable_fderiv ℝ _)).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ w ∂(volume.restrict Ω), |density n w| ≤ (A.lip : ℝ) ^ 2 := fun n =>
    ae_restrict_of_forall_mem hΩo.measurableSet fun w hw => by
      simpa [density] using abs_det_fderiv_le hΩo ((A.lipschitz (n + N)).mono subset_closure) hw
  have hdt : ∀ᵐ w ∂(volume.restrict Ω), Tendsto (fun n => density n w) atTop (𝓝 1) :=
    ae_restrict_of_forall_mem hΩo.measurableSet fun w hw => tendsto_const_nhds.congr' <| by
      filter_upwards [(tendsto_add_atTop_nat N).eventually (A.collar_shrink w hw)] with n hn
      have hloc : (A.map (n + N) : ℂ → ℂ) =ᶠ[𝓝 w] id :=
        Filter.mem_of_superset ((A.collar_closed _).isOpen_compl.mem_nhds hn) fun x hx => A.eq_self _ x hx
      simp [density, hloc.fderiv_eq, ContinuousLinearMap.det]
  choose Ws hWs using fun n => transport_exists_of_lipschitz (curve n) (hcl n)
    (neumannEigenvalue (dom n) j).toReal
  choose Ws' hWs' using fun n => transport_exists_of_lipschitz (γ' n)
    ((hγ' n).lipschitz.choose_spec) (neumannEigenvalue (dom n) j).toReal
  have hvolfin : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hq := lipschitz_quantitative_of_approximation dom j hKγ hcl hclosed
    (fun n => by simp [curve, hclosed])
    (fun u hu => (tendsto_add_atTop_nat N).eventually
      (((A.tendsto.comp γ).mono (fun θ _ => hfr θ : Set.Icc 0 (2 * π) ⊆ γ ⁻¹' closure Ω)) u hu))
    ⟨2 * π * (A.lip * Kγ), fun n => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
        (f := fun θ => ‖deriv (curve n) θ‖) (C := A.lip * Kγ) fun θ _ => by
          rw [norm_norm]; exact_mod_cast norm_deriv_le_of_lipschitz (hcl n)
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; linarith)⟩
    hW hWs
    (fun n => by
      obtain ⟨Kτ, hKτ⟩ := hτL n
      obtain ⟨K', hK'⟩ := (hγ' n).lipschitz
      rw [monodromy_comp hK' (hτm n) hKτ (hτ0 n) (hτ2 n) (hWs' n) (hτc n ▸ hWs n)]
      exact smooth_eigen (hb.subset (A.subset _)) (A.smooth _)
        (((A.map (n + N)).image Ω).symm.toHomotopyEquiv.simplyConnectedSpace)
        (hγ' n) j hj (Ws' n) (hWs' n))
    hvolfin hfin
    (tendsto_volume_of_density hvolfin dom density ((A.lip : ℝ) ^ 2) (fun n => (hmeas n).restrict)
      hbound hdt fun n => by
        rw [volume_image_eq_lintegral hΩo ((A.lipschitz (n + N)).mono subset_closure)
          (A.map (n + N)).injective.injOn, ofReal_integral_eq_lintegral_ofReal]
        · exact Measure.integrableOn_of_bounded hvolfin (hmeas n)
            ((hbound n).mono fun w hw => by rwa [Real.norm_eq_abs])
        · exact Eventually.of_forall fun _ => abs_nonneg _)
    (tendsto_neumannEigenvalue j (fun n => neumannEigenvalue (dom n) j) (fun n => formQ (n + N))
      (fun n => weightedMass Ω (density n)) (fun n => hmin j (n + N))
      (fun S hS hH u hu => (tendsto_add_atTop_nat N).eventually
        (hQ S (Module.finite_of_finrank_eq_succ hS) hH u hu))
      (fun S hS _ => tendstoUniformlyOn_weightedMass _ _ (fun n => (hmeas n).restrict) hbound hdt S
        (Module.finite_of_finrank_eq_succ hS))
      (fun φ hφ lam hlam h => hlim j (fun n => φ n + N)
        (fun a b hab => Nat.add_lt_add_right (hφ hab) N) lam hlam h))
  have hU := norm_sub_one_pos (monodromy_ne_one hb hL hγ _ hE W hW)
  exact lt_of_lt_of_le (ENNReal.lt_add_right (ENNReal.mul_ne_top hvolfin hfin)
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)) hq

/-- **Theorem 10.16, counting form.** For every bounded simply connected Lipschitz domain
and every `E > 0`, `N_N(E) > |Ω| E / (4π)`. -/
theorem strict_neumann_polya_count (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) (hE : 0 < E) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) <
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) :=
  count_of_eigen _ _ hb.measure_lt_top.ne (neumannEigenvalue_monotone Ω)
    (neumannEigenvalue_zero Ω hL.1.1 hL.1.2.nonempty hb)
    (strict_neumann_polya Ω hb hL hsc) E hE

end PolyaNeumann

end
