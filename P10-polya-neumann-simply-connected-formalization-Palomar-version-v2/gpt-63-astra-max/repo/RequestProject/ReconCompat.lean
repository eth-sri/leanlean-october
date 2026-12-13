module

public import RequestProject.BoundaryCompact

/-!
# Compatible traces annihilate the plane waves on the energy circle

If `h` is a compatible trace at energy `E > 0` (orthogonal to the conormal traces of all
Herglotz waves), then the double-layer pairing of `h` with every plane wave
`ePlane ξ`, `4π²|ξ|² = E`, vanishes (`doubleLayer_ePlane_eq_zero`).

The proof writes the Herglotz conormal trace as a superposition of the conormal traces of
plane waves, exchanges the integrals (Fubini), and tests the resulting continuous function
of the direction against itself.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real InnerProductSpace

noncomputable section

namespace PolyaNeumann

local notation "L" => (2*π)
local notation "μ" => volume.restrict (Ioc (0:ℝ) L)

private def Q (k : ℝ) (γ : ℝ → ℂ) (t φ : ℝ) : ℂ :=
  (planeWave k (γ t) φ * -(Complex.I * k)) * reMulCLM φ (-(Complex.I * deriv γ t))

private lemma annihilate {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {E : ℝ}
    {b : BoundaryL2} (hh : Compatible hγ E b) {ψ : ℝ} (hψ : ψ ∈ Icc 0 L) :
    ∫ t in Ioc 0 L, conj (Q (Real.sqrt E) γ t ψ) * b t = 0 := by
  obtain ⟨K,hK⟩ := hγ.lipschitz
  let k := Real.sqrt E
  let B := |k| * K
  let H (t φ : ℝ) := conj (Q k γ t φ) * b t
  let G φ := ∫ t in Ioc 0 L, H t φ
  have hm : Measurable (Function.uncurry H) := by
    have := hK.continuous.measurable
    have := (Lp.stronglyMeasurable b).measurable
    simp only [Function.uncurry,H,Q,reMulCLM_apply_eq_re,planeWave]
    fun_prop
  have hi := (Lp.memLp b).integrable one_le_two
  have hb (t φ) : ‖H t φ‖ ≤ B * ‖b t‖ := by
    unfold H; rw [norm_mul,Complex.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold Q B
    rw [norm_mul,norm_mul,norm_planeWave,one_mul,norm_neg,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((reMulCLM φ).le_opNorm _ |>.trans ?_) (by positivity)
    rw [norm_neg,norm_mul,Complex.norm_I,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reMulCLM_le _)).trans (norm_deriv_le_of_lipschitz hK)
  have hc : Continuous G := continuous_of_dominated
    (fun φ => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hb _ _) (hi.norm.const_mul B)
    (Eventually.of_forall fun t => by
      simp only [H,Q,reMulCLM_apply_eq_re,planeWave]; fun_prop)
  have hG : IsDirDensity G := by
    rw [IsDirDensity, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact memLp_continuousOn_compact isCompact_Icc hc
  have hprod : Integrable (fun p : ℝ × ℝ => conj (G p.2) * H p.1 p.2) ((μ).prod μ) := by
    refine ((hi.norm.const_mul B).mul_prod (hG.integrable one_le_two).norm).mono'
      ((hc.star.comp continuous_snd).measurable.mul hm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul,Complex.norm_conj,mul_comm]; exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  have he (t) : conj (herglotzConormal k G γ t) * b t =
      ((L:ℝ):ℂ)⁻¹ * (∫ φ in Ioc 0 L, conj (G φ) * H t φ) := by
    rw [herglotzConormal,funext (herglotzWave_eq _ _),(fderiv_coeff_integral hG.intervalIntegrable k 0 _).2,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, map_mul, map_inv₀,Complex.conj_ofReal,mul_assoc,
      ← integral_conj, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [H,Q,map_mul,Int.cast_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul,mul_assoc]
  have hs := hh G hG
  change ⟪(herglotzConormal_memLp_boundary hγ hG k).toLp _, b⟫_ℂ = 0 at hs
  rw [← Lp.toLp_coeFn b, inner_toLp_pair] at hs <;> try exact Lp.memLp b
  simp_rw [he] at hs
  rw [integral_const_mul,integral_integral_swap (f := fun t φ => conj (G φ) * H t φ) hprod] at hs
  have hz : hG.toLp _ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ),inner_toLp_pair]
    unfold G
    simp_rw [integral_const_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by simp [Real.pi_ne_zero])
  have h : G =ᵐ[μ] fun _ => 0 := hG.coeFn_toLp.symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 μ)
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact Measure.eqOn_Icc_of_ae_eq volume Real.two_pi_pos.ne h hc.continuousOn continuousOn_const hψ

/-- The plane wave `ePlane ξ` on the circle `2π|ξ| = k` is a conjugate plane wave. -/
lemma ePlane_eq_conj_planeWave (k ψ : ℝ) (z : ℂ) :
    ePlane (-(((k / (2 * π) : ℝ) : ℂ) * Complex.exp (ψ * Complex.I))) z =
      conj (planeWave k z ψ) := by
  unfold ePlane planeWave
  rw [← Complex.exp_conj]
  congr 1
  have hc : conj (Complex.exp (ψ * Complex.I)) = Complex.exp (-(ψ * Complex.I)) := by
    rw [← Complex.exp_conj]; simp
  have hre : (conj z * -(((k / (2 * π) : ℝ) : ℂ) * Complex.exp (ψ * Complex.I))).re =
      -(k / (2 * π)) * (z * Complex.exp (-(ψ * Complex.I))).re := by
    rw [← Complex.conj_re, map_mul, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal, hc]
    simp only [mul_neg, Complex.neg_re]
    rw [mul_left_comm, Complex.re_ofReal_mul]
    ring
  rw [hre]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma fderiv_ePlane_apply (k ψ : ℝ) (z w : ℂ) :
    fderiv ℝ (ePlane (-(((k / (2 * π) : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)))) z w =
      conj ((planeWave k z ψ * -(Complex.I * k)) * reMulCLM ψ w) := by
  have hfun : ePlane (-(((k / (2 * π) : ℝ) : ℂ) * Complex.exp (ψ * Complex.I))) =
      fun z => Complex.conjCLE.toContinuousLinearMap (planeWave k z ψ) :=
    funext fun z => ePlane_eq_conj_planeWave k ψ z
  have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := planeWave k z ψ)).comp z
    (hasFDerivAt_planeWave k z ψ)
  have hd' := hd.fderiv
  simp only [Function.comp_def] at hd'
  rw [hfun, hd']
  simp

private theorem recon_energy_circle_direction {k : ℝ} {ξ : ℂ}
    (hξn : ‖ξ‖ = k / (2 * π)) :
    ∃ ψ ∈ Icc (0 : ℝ) (2 * π),
      ξ = -(((k / (2 * π) : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) := by
  have hrep : ((‖-ξ‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (-ξ) : ℂ) * Complex.I) = -ξ :=
    Complex.norm_mul_exp_arg_mul_I (-ξ)
  rw [norm_neg, hξn] at hrep
  rcases le_or_gt 0 (Complex.arg (-ξ)) with h0 | h0
  · refine ⟨Complex.arg (-ξ), ⟨h0, ?_⟩, ?_⟩
    · linarith [Complex.arg_le_pi (-ξ), Real.pi_pos]
    · rw [hrep, neg_neg]
  · refine ⟨Complex.arg (-ξ) + 2 * π,
      ⟨by linarith [Complex.neg_pi_lt_arg (-ξ)], by linarith⟩, ?_⟩
    have he : Complex.exp (((Complex.arg (-ξ) + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Complex.arg (-ξ) : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [he, hrep, neg_neg]

/-- Compatible traces annihilate the plane waves `e^{-2πi⟨z, ξ⟩}` with `4π²|ξ|² = E`. -/
theorem doubleLayer_ePlane_eq_zero {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {E : ℝ}
    {b : BoundaryL2} (hh : Compatible hγ E b) {ξ : ℂ}
    (hξ : 4 * π ^ 2 * ‖ξ‖ ^ 2 = E) : doubleLayer γ b (ePlane ξ) = 0 := by
  have h2π := Real.two_pi_pos
  let k := Real.sqrt E
  have hξn : ‖ξ‖ = k / (2 * π) := by
    unfold k; rw [eq_div_iff h2π.ne', ← hξ]
    rw [show 4 * π ^ 2 * ‖ξ‖ ^ 2 = (‖ξ‖ * (2 * π)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  obtain ⟨ψ, hψ, hξψ⟩ := recon_energy_circle_direction hξn
  -- conclude
  rw [hξψ, doubleLayer, intervalIntegral.integral_of_le h2π.le]
  rw [← annihilate hγ hh hψ]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [fderiv_ePlane_apply,mul_comm]; rfl)

end PolyaNeumann
end
