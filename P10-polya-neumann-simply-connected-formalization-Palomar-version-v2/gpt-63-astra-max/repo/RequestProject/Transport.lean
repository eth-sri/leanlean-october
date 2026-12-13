module

public import RequestProject.Shift
public import RequestProject.IntervalLip

/-!
# Boundary transport and its monodromy (Sections 4 and 10 of the paper)

For a closed Lipschitz boundary curve `γ : [0, L] → ∂Ω` (`L = 2π`) and an energy
`E = k² > 0`, the transport `W_E` solves
`W_E' = C_E W_E`, `W_E(0) = I`, with
`C_E(θ) = -(i k / 2) (γ'(θ) S_N^* + conj (γ'(θ)) S_N)`,
and the monodromy is `U_E = V_E^*`, `V_E = W_E(L)`.
Solutions are Lipschitz and solve the equation almost everywhere.
-/

@[expose] public section

open scoped ComplexConjugate Real
open MeasureTheory Filter Set

noncomputable section

namespace PolyaNeumann

/-- The winding number `(2πi)⁻¹ ∫₀^{2π} γ'(θ) / (γ(θ) - z) dθ` of a Lipschitz curve. -/
def windingNumber (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), deriv γ θ / (γ θ - z)

/-- A positively oriented Lipschitz Jordan parametrization over one period.
We only require a lower bound on speed, not an arclength parametrization. -/
structure IsBoundaryParam (Ω : Set ℂ) (γ : ℝ → ℂ) : Prop where
  lipschitz : ∃ K, LipschitzWith K γ
  periodic : Function.Periodic γ (2 * π)
  injOn : Set.InjOn γ (Set.Ico 0 (2 * π))
  image : γ '' Set.Icc 0 (2 * π) = frontier Ω
  speed : ∃ c : ℝ, 0 < c ∧ ∀ᵐ θ, c ≤ ‖deriv γ θ‖
  inside : ∀ z ∈ Ω, windingNumber γ z = 1
  outside : ∀ z, z ∉ closure Ω → windingNumber γ z = 0

local notation "L" => (2 * π)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)

/-- The linear dependence on the tangent for wavenumber one. -/
def B : ℂ →L[ℝ] Op := LinearMap.toContinuousLinearMap {
  toFun := fun z => -(Complex.I / 2) • (z • ContinuousLinearMap.adjoint shiftN + conj z • shiftN)
  map_add' := by intros; simp only [map_add, add_smul]; module
  map_smul' := by
    intros; simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply,
      real_smul_eq_coe_smul_clm]; module }

def transportCoeff (γ : ℝ → ℂ) (E s : ℝ) := Real.sqrt E • B (deriv γ s)

structure IsTransport (γ : ℝ → ℂ) (E : ℝ) (W : ℝ → Op) : Prop where
  lip : Lip W
  zero : W 0 = 1
  ae : ∀ᵐ t, t ∈ J → HasDerivAt W (transportCoeff γ E t * W t) t

def monodromy (W : ℝ → Op) : Op := ContinuousLinearMap.adjoint (W L)

lemma transportCoeff_star (γ : ℝ → ℂ) (E t : ℝ) :
    star (transportCoeff γ E t) = -transportCoeff γ E t := by
  rw [transportCoeff,star_smul,star_trivial,← smul_neg]
  congr 1
  simp [B,ContinuousLinearMap.star_eq_adjoint,add_comm,neg_div]

/-- The `n`-th coordinate of `C_E(s) g`. -/
lemma transportCoeff_apply_coord (γ : ℝ → ℂ) (E s : ℝ) (g : Ell2) (n : ℕ) :
    (transportCoeff γ E s g : ℕ → ℂ) n =
      (-(Complex.I * (Real.sqrt E : ℂ)) / 2) *
        (deriv γ s * (shiftWeight n * (g : ℕ → ℂ) (n + 1)) +
          conj (deriv γ s) * (shiftN g : ℕ → ℂ) n) := by
  unfold transportCoeff
  rw [real_smul_eq_coe_smul_clm]
  simp only [B,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_mk,AddHom.coe_mk,smul_apply, add_apply, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, shiftAdj_apply]
  ring

lemma start_mem : (0:ℝ) ∈ J := ⟨le_rfl,Real.two_pi_pos.le⟩
lemma stop_mem : L ∈ J := ⟨Real.two_pi_pos.le,le_rfl⟩

/-- Construct the transport from the Volterra integral equation. -/
theorem transport_exists_of_lipschitz (γ : ℝ → ℂ) {K : NNReal} (hK : LipschitzWith K γ)
    (E : ℝ) : ∃ W, IsTransport γ E W := by
  have hm : AEStronglyMeasurable (transportCoeff γ E) volume :=
    (B.continuous.comp_aestronglyMeasurable (measurable_deriv γ).aestronglyMeasurable).const_smul (Real.sqrt E)
  let M := ‖Real.sqrt E‖ * (‖B‖ * K)
  have hb s : ‖transportCoeff γ E s‖ ≤ M := by
    rw [transportCoeff,norm_smul]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm_of_le (norm_deriv_le_of_lipschitz hK)) (norm_nonneg _)
  obtain ⟨W,hc,hw⟩ := exists_volterra_solution hm hb L
  have hL := uIcc_of_le Real.two_pi_pos.le
  have hi := (intervalIntegrable_of_bounded hm hb 0 L).mul_continuousOn (g := W) (hL.symm ▸ hc)
  refine ⟨W,?_,by simpa using hw 0 start_mem,?_⟩
  · obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    obtain ⟨A,hA⟩ := lip_primitive hi (M := M * D) (fun t ht => (norm_mul_le _ _).trans
      (mul_le_mul (hb t) (hD t (hL ▸ ht)) (norm_nonneg _) ((norm_nonneg _).trans (hb t))))
    rw [hL] at hA
    refine ⟨A, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [hw x hx,hw y hy,dist_add_left]; exact hA.dist_le_mul x hx y hy
  · have hd := hi.ae_hasDerivAt_integral
    rw [hL] at hd
    filter_upwards [ae_Ioo,hd] with t ht h h'
    exact ((h h' 0 start_mem).const_add 1).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds (ht h').1 (ht h').2) hw)

end PolyaNeumann
