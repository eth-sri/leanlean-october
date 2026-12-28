module

public import Mathlib
public import PottsDiscontinuity.Bethe.ThetaK
public import PottsDiscontinuity.Bethe.FourierPoisson

/-!
# Proposition 2.1: the equations (cBE_Δ), (cOE_Δ) and the change of variables `x = k(α)`

Source: arXiv:1611.09877v2, §2.1 (equations (cBE_Δ), (cOE_Δ) and the proof of Proposition 2.1).

* `d1Theta`, `d2Theta`: the partial derivatives `∂₁Θ`, `∂₂Θ` of `theta`;
* `cBEop`, `IsCBESolution`: the equation (cBE_Δ); `cOEop`, `IsCOESolution`: the equation (cOE_Δ);
* `kInv`: explicit inverse of `kMap` (`kMap_kInv`, `kInv_kMap`);
* `Rtrans`, `Ttrans`, `PsiFn`: `R = 2π ρ(k) k'`, `T = 2π τ(k)`, `Ψ = (Θ(k·,-π) + Θ(k·,π))/2`;
* `isCBESolution_iff`, `isCOESolution_iff`: the change of variables turns (cBE), (cOE) into
  (cBE'): `R + (1/2π) Ξ_{2λ} * R = Ξ_λ` and (cOE'): `T + (1/2π) Ξ_{2λ} * T = Ψ` on `[-π, π]`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set intervalIntegral

namespace PottsDiscontinuity.Bethe

/-- The inverse `x ↦ α` of `kMap lam` (explicit closed form):
`k_λ^{-1}(x) = x - 2 arctan (sin x / (e^λ + cos x))`. -/
noncomputable def kInv (lam x : ℝ) : ℝ :=
  x - 2 * Real.arctan (x.sin / (lam.exp + x.cos))

theorem exp_add_cos_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : 0 < lam.exp + x.cos := by
  grind [Real.add_one_lt_exp, Real.neg_one_le_cos]

theorem continuous_kInv {lam : ℝ} (hlam : 0 < lam) : Continuous (kInv lam) := by
  refine continuous_id.sub (continuous_const.mul (Real.continuous_arctan.comp ?_))
  exact Real.continuous_sin.div (continuous_const.add Real.continuous_cos)
    fun x => (exp_add_cos_pos hlam x).ne'

theorem analyticAt_kInv {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : AnalyticAt ℝ (kInv lam) x := analyticAt_id.sub (analyticAt_const.mul ((analyticAt_real_arctan _).comp (Real.analyticAt_sin.div (analyticAt_const.add Real.analyticAt_cos) (exp_add_cos_pos hlam x).ne')))

theorem exp_I_mul_kInv {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Complex.exp (I * (kInv lam x)) =
      (Complex.exp (I * x) * lam.exp + 1) / (lam.exp + Complex.exp (I * x)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = x.sin / (lam.exp + x.cos) := by simp
  have hk : kInv lam x = x - 2 * t.arctan := by rw [ht]; rfl
  have ha' : (lam.exp + (x.cos : ℂ)) ≠ 0 := by exact_mod_cast (exp_add_cos_pos hlam x).ne'
  have hts : t * (lam.exp + x.cos) = (x.sin : ℂ) := by
    simp_all
  have hu  := exp_I_mul_ofReal x
  have hub  :=
    exp_neg_I_mul_ofReal x
  have h1 : Complex.exp (I * (kInv lam x)) = Complex.exp (I * x) *
      (Complex.exp ((2 * t.arctan : ℝ) * I))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add, hk]
    push_cast
    ring
  rw [h1, exp_two_arctan_mul_I, inv_div]
  have hE1 : lam.exp + Complex.exp (I * x) =
      (lam.exp + x.cos) * (1 + t * I) := by
    grind
  have huu : Complex.exp (I * x) * Complex.exp (-(I * x)) = 1 := by
    rw [← Complex.exp_add]; simp
  grind

theorem kMap_kInv {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : kMap lam (kInv lam x) = x := by
  have key : (fun x => kMap lam (kInv lam x)) = fun x => x := by
    refine eq_of_exp_eq  ?_ continuous_id ?_ 0 ?_
    · exact (continuous_kMap hlam).comp (continuous_kInv hlam)
    · grind [Complex.exp_ne_zero, mul_comm, exp_I_mul_kMap_unit, exp_I_mul_kInv]
    simp_all [kInv, kMap]
  exact congrFun key x

theorem kInv_kMap {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : kInv lam (kMap lam α) = α :=
  (strictMono_kMap hlam).injective (kMap_kInv hlam _)

theorem kInv_mem_Icc {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Icc (-π) π) :
    kInv lam x ∈ Icc (-π) π := by
  have hm := strictMono_kMap hlam
  have h := kMap_kInv hlam x
  constructor
  · by_contra hlt
    have := hm (not_le.mp hlt)
    grind [kMap_neg_pi]
  by_contra hlt
  have := hm (not_le.mp hlt)
  grind [kMap_pi]

theorem kMap_mem_Icc {lam : ℝ} (hlam : 0 < lam) {α : ℝ} (hα : α ∈ Icc (-π) π) :
    kMap lam α ∈ Icc (-π) π := mapsTo_kMap hlam hα

/-! ### The operators of (cBE) and (cOE) -/

/-- `∂₁Θ_Δ(x, y)`, the partial derivative of the Bethe phase in its first variable. -/
noncomputable def d1Theta (Δ x y : ℝ) : ℝ := deriv (fun s => theta Δ s y) x

/-- `∂₂Θ_Δ(x, y)`, the partial derivative of the Bethe phase in its second variable. -/
noncomputable def d2Theta (Δ x y : ℝ) : ℝ := deriv (fun t => theta Δ x t) y

/-- The right-hand side of (cBE_Δ): `1 + ∫_{-π}^{π} ∂₁Θ(x,y) ρ(y) dy`. -/
noncomputable def cBEop (Δ : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 + ∫ y in (-π)..π, d1Theta Δ x y * ρ y

/-- `ρ` solves (cBE_Δ): `2π ρ(x) = 1 + ∫_{-π}^{π} ∂₁Θ(x,y) ρ(y) dy` for all `x ∈ [-π, π]`. -/
def IsCBESolution (Δ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-π) π, 2 * π * ρ x = cBEop Δ ρ x

/-- The right-hand side of (cOE_Δ):
`(Θ(x,-π) + Θ(x,π))/2 - ∫_{-π}^{π} ∂₂Θ(x,y) τ(y) dy`. -/
noncomputable def cOEop (Δ : ℝ) (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (theta Δ x (-π) + theta Δ x π) / 2 - ∫ y in (-π)..π, d2Theta Δ x y * τ y

/-- `τ` solves (cOE_Δ): `2π τ(x) = (Θ(x,-π)+Θ(x,π))/2 - ∫_{-π}^{π} ∂₂Θ(x,y) τ(y) dy` for all
`x ∈ [-π, π]`. -/
def IsCOESolution (Δ : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-π) π, 2 * π * τ x = cOEop Δ τ x

/-! ### The change of variables `x = k(α)` -/

/-- `R(α) = 2π ρ(k(α)) k'(α)`. -/
noncomputable def Rtrans (Δ : ℝ) (ρ : ℝ → ℝ) (α : ℝ) : ℝ :=
  2 * π * ρ (kMap (lamOf Δ) α) * deriv (kMap (lamOf Δ)) α

/-- `T(α) = 2π τ(k(α))`. -/
noncomputable def Ttrans (Δ : ℝ) (τ : ℝ → ℝ) (α : ℝ) : ℝ :=
  2 * π * τ (kMap (lamOf Δ) α)

/-- `Ψ(α) = (Θ(k(α),-π) + Θ(k(α),π))/2`. -/
noncomputable def PsiFn (Δ : ℝ) (α : ℝ) : ℝ :=
  (theta Δ (kMap (lamOf Δ) α) (-π) + theta Δ (kMap (lamOf Δ) α) π) / 2

theorem Rtrans_eq {Δ : ℝ} (hΔ : Δ < -1) (ρ : ℝ → ℝ) (α : ℝ) :
    Rtrans Δ ρ α = 2 * π * ρ (kMap (lamOf Δ) α) * Xi (lamOf Δ) α := by
  grind [Rtrans, deriv_kMap, lamOf_pos]

theorem integral_Icc_comp_kMap {lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℝ) :
    ∫ y in (-π)..π, g y = ∫ β in (-π)..π, Xi lam β * g (kMap lam β) := by
  have hpi := Real.pi_pos
  have hcov := integral_image_eq_integral_abs_deriv_smul (s := Icc (-π) π) 
     measurableSet_Icc (fun x _ => (hasDerivAt_kMap hlam x).hasDerivWithinAt)
    (strictMono_kMap hlam).injective.injOn g
  rw [(bijOn_kMap hlam).image_eq] at hcov
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  simp_all [abs_of_pos, Xi_pos]

/-- Change of variables `x = k(α)` in (cBE): for every function `ρ` and every `α`,
`cBEop ρ (k α) = 1 - (1/(2π Ξ_λ(α))) ∫_{-π}^{π} Ξ_{2λ}(α-β) (2π ρ(k β) Ξ_λ(β)) dβ`. -/
theorem cBEop_kMap {Δ : ℝ} (hΔ : Δ < -1) (ρ : ℝ → ℝ) (α : ℝ) :
    cBEop Δ ρ (kMap (lamOf Δ) α) =
      1 - (2 * π * Xi (lamOf Δ) α)⁻¹ *
        ∫ β in (-π)..π, Xi (2 * lamOf Δ) (α - β) * (2 * π * ρ (kMap (lamOf Δ) β) * Xi (lamOf Δ) β) := by
  have hlam := lamOf_pos hΔ
  have hcosh := cosh_lamOf hΔ
  have hpi := Real.pi_pos
  have hXa := Xi_pos hlam α
  unfold cBEop
  rw [integral_Icc_comp_kMap hlam]
  have h1 : ∀ β : ℝ, Xi (lamOf Δ) β * (d1Theta Δ (kMap (lamOf Δ) α) (kMap (lamOf Δ) β) * ρ (kMap (lamOf Δ) β)) =
      -((2 * π * Xi (lamOf Δ) α)⁻¹ *
        (Xi (2 * lamOf Δ) (α - β) * (2 * π * ρ (kMap (lamOf Δ) β) * Xi (lamOf Δ) β))) := by
    grind [d1Theta, deriv_theta_left_kMap]
  simp_rw [h1]
  grind [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]

/-- Change of variables `x = k(α)` in (cOE): for every function `τ` and every `α`,
`cOEop τ (k α) = Ψ(α) - ∫_{-π}^{π} Ξ_{2λ}(α-β) τ(k β) dβ`. -/
theorem cOEop_kMap {Δ : ℝ} (hΔ : Δ < -1) (τ : ℝ → ℝ) (α : ℝ) :
    cOEop Δ τ (kMap (lamOf Δ) α) =
      PsiFn Δ α - ∫ β in (-π)..π, Xi (2 * lamOf Δ) (α - β) * τ (kMap (lamOf Δ) β) := by
  have hlam := lamOf_pos hΔ
  have hcosh := cosh_lamOf hΔ
  unfold cOEop PsiFn
  rw [integral_Icc_comp_kMap hlam]
  grind [d2Theta, Xi_pos, deriv_theta_right_kMap]

theorem xiConv_Rtrans {Δ : ℝ} (hΔ : Δ < -1) (ρ : ℝ → ℝ) (α : ℝ) :
    xiConv (2 * lamOf Δ) (Rtrans Δ ρ) α =
      (2 * π)⁻¹ * ∫ β in (-π)..π,
        Xi (2 * lamOf Δ) (α - β) * (2 * π * ρ (kMap (lamOf Δ) β) * Xi (lamOf Δ) β) := by
  grind [Rtrans_eq, xiConv]

theorem xiConv_Ttrans {Δ : ℝ} (τ : ℝ → ℝ) (α : ℝ) :
    xiConv (2 * lamOf Δ) (Ttrans Δ τ) α =
      ∫ β in (-π)..π, Xi (2 * lamOf Δ) (α - β) * τ (kMap (lamOf Δ) β) := by
  grind [Real.pi_pos, xiConv, Ttrans, intervalIntegral.integral_const_mul]

/-- Pointwise form of the change of variables for (cBE): the equation at `x = k(α)` is
equivalent to (cBE') at `α`. -/
theorem cBE_at_iff {Δ : ℝ} (hΔ : Δ < -1) (ρ : ℝ → ℝ) (α : ℝ) :
    (2 * π * ρ (kMap (lamOf Δ) α) = cBEop Δ ρ (kMap (lamOf Δ) α)) ↔
      Rtrans Δ ρ α + xiConv (2 * lamOf Δ) (Rtrans Δ ρ) α = Xi (lamOf Δ) α := by
  grind [lamOf_pos, Xi_pos, cBEop_kMap, Rtrans_eq, xiConv_Rtrans]

/-- Pointwise form of the change of variables for (cOE). -/
theorem cOE_at_iff {Δ : ℝ} (hΔ : Δ < -1) (τ : ℝ → ℝ) (α : ℝ) :
    (2 * π * τ (kMap (lamOf Δ) α) = cOEop Δ τ (kMap (lamOf Δ) α)) ↔
      Ttrans Δ τ α + xiConv (2 * lamOf Δ) (Ttrans Δ τ) α = PsiFn Δ α := by
  grind [cOEop_kMap, xiConv_Ttrans, Ttrans]

/-- (cBE) is equivalent to (cBE') for `R = 2π ρ(k·) k'`: for `x = k(α)`,
`R + (1/2π) Ξ_{2λ} * R = Ξ_λ`. -/
theorem isCBESolution_iff {Δ : ℝ} (hΔ : Δ < -1) (ρ : ℝ → ℝ) :
    IsCBESolution Δ ρ ↔ ∀ α ∈ Icc (-π) π,
      Rtrans Δ ρ α + xiConv (2 * lamOf Δ) (Rtrans Δ ρ) α = Xi (lamOf Δ) α := by
  have hlam := lamOf_pos hΔ
  constructor
  · intro h α hα
    exact (cBE_at_iff hΔ ρ α).1 (h _ (kMap_mem_Icc hlam hα))
  intro h x hx
  have hα := kInv_mem_Icc hlam hx
  grind [cBE_at_iff, kMap_kInv]

/-- (cOE) is equivalent to (cOE') for `T = 2π τ(k·)`: `T + (1/2π) Ξ_{2λ} * T = Ψ`. -/
theorem isCOESolution_iff {Δ : ℝ} (hΔ : Δ < -1) (τ : ℝ → ℝ) :
    IsCOESolution Δ τ ↔ ∀ α ∈ Icc (-π) π,
      Ttrans Δ τ α + xiConv (2 * lamOf Δ) (Ttrans Δ τ) α = PsiFn Δ α := by
  have hlam := lamOf_pos hΔ
  constructor
  · intro h α hα
    exact (cOE_at_iff hΔ τ α).1 (h _ (kMap_mem_Icc hlam hα))
  intro h x hx
  have hα := kInv_mem_Icc hlam hx
  grind [cOE_at_iff, kMap_kInv]

end PottsDiscontinuity.Bethe
