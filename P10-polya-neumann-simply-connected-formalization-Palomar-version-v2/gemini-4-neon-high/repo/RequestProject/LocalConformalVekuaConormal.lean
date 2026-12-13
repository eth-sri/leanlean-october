module

public import RequestProject.LocalConformalVekuaSeries
public import RequestProject.NeumannH1FirstOrderGreen
public import RequestProject.DiskHardyConormal
public import RequestProject.LocalConformalBoundaryLoad
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ComplexConjugate

private lemma coeff_succ_norm (E : ℂ) (j : ℕ) :
    ‖physicalVekuaCoeff E (j + 1)‖ ≤ ‖-E / 4‖ * ‖physicalVekuaCoeff E j‖ := by
  have h := congrArg norm (physicalVekuaCoeff_succ E j)
  simp only [norm_mul, Complex.norm_natCast] at h
  exact (le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast (by omega : 1 ≤ j + 1))).trans_eq h

def boundedPhysicalVekuaGradientB {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X) (E : ℂ) : X →L[ℂ] H :=
  ∑' j : ℕ, physicalVekuaCoeff E (j + 1) • (M.comp ((M ^ j).comp (U.comp (J ^ j))))

private lemma boundedPhysicalVekuaGradientB_hasSum_apply {X H : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X) (E : ℂ) (b : X) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E (j + 1) • (M ^ (j + 1)) (U ((J ^ j) b)))
      (boundedPhysicalVekuaGradientB M U J E b) := by
  have hsum : Summable (fun j : ℕ => ‖physicalVekuaCoeff E (j + 1) • (M.comp ((M ^ j).comp (U.comp (J ^ j))))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by
        let T := (M ^ j).comp (U.comp (J ^ j))
        change ‖physicalVekuaCoeff E (j + 1) • M.comp T‖ ≤ _ * ‖physicalVekuaCoeff E j • T‖
        rw [norm_smul, norm_smul]
        calc _ ≤ (‖-E / 4‖ * ‖physicalVekuaCoeff E j‖) * (‖M‖ * ‖T‖) :=
              mul_le_mul (coeff_succ_norm E j) (M.opNorm_comp_le T) (norm_nonneg _) (by positivity)
          _ = _ := by ring)
      ((summable_norm_boundedPhysicalVekuaTerm M U J E).mul_left (‖-E / 4‖ * ‖M‖))
  have h := (ContinuousLinearMap.apply ℂ H b).hasSum hsum.of_norm.hasSum
  exact h.congr_fun fun j => by
    symm
    change physicalVekuaCoeff E (j + 1) • M ((M ^ j) (U ((J ^ j) b))) = _
    rw [pow_succ', ContinuousLinearMap.mul_apply]

section PhysicalCoordinates
variable (D : ConformalChart)

local notation "UF" => localConformalHardyH1Extension D
local notation "JF" => localConformalHardyPrimitive D
local notation "MF" => neumannH1AffineMultiplier D.hb
local notation "VF" => localConformalVekuaH1 D

def localConformalVekuaRemainder (p E : ℂ) : L2Z →L[ℂ] NeumannH1 D.Ω := VF p E - UF

def localConformalVekuaGradientA (p E : ℂ) : L2Z →L[ℂ] NeumannH1 D.Ω := (-E / 4) • ((VF p E).comp JF)

def localConformalVekuaGradientB (p E : ℂ) : L2Z →L[ℂ] NeumannH1 D.Ω :=
  boundedPhysicalVekuaGradientB (MF p) UF JF E

local notation "RF" => localConformalVekuaRemainder D
local notation "AF" => localConformalVekuaGradientA D
local notation "BF" => localConformalVekuaGradientB D

theorem localConformalVekuaRemainder_apply (p E : ℂ) (b : L2Z) : RF p E b = VF p E b - UF b := rfl

theorem localConformalVekuaGradientA_apply (p E : ℂ) (b : L2Z) : AF p E b = (-E / 4) • VF p E (JF b) := rfl

theorem localConformalVekuaRemainder_hasSum (p E : ℂ) (b : L2Z) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E (j + 1) • ((MF p) ^ (j + 1)) (UF ((JF ^ (j + 1)) b))) (RF p E b) := by
  simpa only [Finset.sum_range_one, physicalVekuaCoeff_zero, pow_zero, ContinuousLinearMap.one_apply,
    one_smul, localConformalVekuaRemainder_apply] using (hasSum_nat_add_iff' 1).2 (localConformalVekuaH1_hasSum D p E b)

theorem localConformalVekuaGradientA_hasSum (p E : ℂ) (b : L2Z) :
    HasSum (fun j : ℕ => (physicalVekuaCoeff E (j + 1) * ((j + 1 : ℕ) : ℂ)) •
      ((MF p) ^ j) (UF ((JF ^ (j + 1)) b))) (AF p E b) := by
  simpa only [localConformalVekuaGradientA_apply, physicalVekuaCoeff_succ, pow_succ,
    ContinuousLinearMap.mul_apply, smul_smul] using (localConformalVekuaH1_hasSum D p E (JF b)).const_smul (-E / 4)

theorem localConformalVekuaGradientB_hasSum (p E : ℂ) (b : L2Z) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E (j + 1) • ((MF p) ^ (j + 1)) (UF ((JF ^ j) b))) (BF p E b) :=
  boundedPhysicalVekuaGradientB_hasSum_apply (MF p) UF JF E b

variable {γ : ℝ → ℂ} (hγ : IsBoundaryParam D.Ω γ)

def localConformalVekuaConormalRemainder (p E : ℂ) : L2Z →L[ℂ] BoundaryL2 :=
  (h1BoundaryNormalXMultiplier hγ).comp ((h1BoundaryTrace D.hb D.hL hγ).comp (AF p E + BF p E)) +
    (h1BoundaryNormalYMultiplier hγ).comp ((h1BoundaryTrace D.hb D.hL hγ).comp (Complex.I • (AF p E - BF p E)))

theorem localConformalVekuaConormalRemainder_ae (p E : ℂ) (b : L2Z) :
    (localConformalVekuaConormalRemainder D hγ p E b : ℝ → ℂ) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))]
      fun θ => -Complex.I * deriv γ θ * h1BoundaryTrace D.hb D.hL hγ (AF p E b) θ +
        Complex.I * conj (deriv γ θ) * h1BoundaryTrace D.hb D.hL hγ (BF p E b) θ := by
  have hd := h1GradientConormalDensity_ae D.hb D.hL hγ (AF p E b + BF p E b) (Complex.I • (AF p E b - BF p E b))
  rw [map_add, map_smul, map_sub] at hd
  filter_upwards [hd, Lp.coeFn_add (h1BoundaryTrace D.hb D.hL hγ (AF p E b)) (h1BoundaryTrace D.hb D.hL hγ (BF p E b)),
    Lp.coeFn_smul Complex.I (h1BoundaryTrace D.hb D.hL hγ (AF p E b) - h1BoundaryTrace D.hb D.hL hγ (BF p E b)),
    Lp.coeFn_sub (h1BoundaryTrace D.hb D.hL hγ (AF p E b)) (h1BoundaryTrace D.hb D.hL hγ (BF p E b))]
    with θ hθ ha hi hs
  change h1GradientConormalDensity D.hb D.hL hγ (AF p E b + BF p E b) (Complex.I • (AF p E b - BF p E b)) θ = _
  rw [hθ, ha, hi]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, Pi.sub_apply]
  apply Complex.ext <;> simp <;> ring

variable {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c)
    (hcoord : ∀ θ, D.F (circleMap 0 1 θ) = γ (τ θ))

def localConformalVekuaNormalizedConormalRemainder (p E : ℂ) (b : L2Z) : L2Z :=
  localConformalBoundaryLoad hτ (localConformalVekuaConormalRemainder D hγ p E b)

private lemma grad0_eq_wirt (Ω : Set ℂ) (u : NeumannH1 Ω) :
    h1Gradient Ω 0 u = h1WirtingerD Ω u + h1WirtingerDbar Ω u := by
  rw [h1WirtingerD_apply, h1WirtingerDbar_apply]; module

private lemma grad1_eq_wirt (Ω : Set ℂ) (u : NeumannH1 Ω) :
    h1Gradient Ω 1 u = Complex.I • (h1WirtingerD Ω u - h1WirtingerDbar Ω u) := by
  rw [h1WirtingerD_apply, h1WirtingerDbar_apply]; simp only [smul_sub, smul_add, smul_smul]
  match_scalars <;> ring_nf; all_goals simp only [Complex.I_sq, neg_neg]

private lemma div_eq_wirt (Ω : Set ℂ) (A B : NeumannH1 Ω) :
    h1GradientDivergence Ω (A + B) (Complex.I • (A - B)) =
      (2 : ℂ) • (h1WirtingerDbar Ω A + h1WirtingerD Ω B) := by
  change h1Gradient Ω 0 (A + B) + h1Gradient Ω 1 (Complex.I • (A - B)) = _
  rw [map_add, map_smul, map_sub, h1WirtingerDbar_apply, h1WirtingerD_apply]; module

private lemma clm_smul_add {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y) (c a : ℂ) (r x y : H)
    (he : G r = a • V x + V y) : G (c • r) = V ((c * a) • x + c • y) := by
  rw [map_smul, he, map_add, map_smul, map_smul, smul_add, smul_smul]

private lemma clm_smul_sub {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y) (c a d : ℂ) (r x y : H)
    (he : G r = d • (a • V x - V y)) : G (c • r) = V (d • ((c * a) • x - c • y)) := by
  rw [map_smul, he, map_smul, map_sub, map_smul, map_smul]; module

private lemma hasSum_lin {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y)
    (r a b : ℕ → H) (R A B : H) (hr : HasSum r R) (ha : HasSum a A) (hb : HasSum b B)
    (he : ∀ j, G (r j) = V (a j + b j)) : G R = V (A + B) :=
  ((G.hasSum hr).congr_fun fun j => (he j).symm).unique (V.hasSum (ha.add hb))

private lemma hasSum_lin_sub {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y) (c : ℂ)
    (r a b : ℕ → H) (R A B : H) (hr : HasSum r R) (ha : HasSum a A) (hb : HasSum b B)
    (he : ∀ j, G (r j) = V (c • (a j - b j))) : G R = V (c • (A - B)) :=
  ((G.hasSum hr).congr_fun fun j => (he j).symm).unique (V.hasSum ((ha.sub hb).const_smul c))

private lemma hasSum_lin_smul {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y) (c : ℂ)
    (r a : ℕ → H) (R A : H) (hr : HasSum r R) (ha : HasSum a A)
    (he : ∀ j, G (r j) = c • V (a j)) : G R = c • V A :=
  ((G.hasSum hr).congr_fun fun j => (he j).symm).unique ((V.hasSum ha).const_smul c)

private lemma clm_smul_eq {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G V : H →L[ℂ] Y) (c1 c2 a c3 : ℂ) (r x : H)
    (hc : c1 * a = c3 * c2) (he : G r = a • V x) : G (c1 • r) = c3 • V (c2 • x) := by
  rw [map_smul, he, smul_smul, hc, map_smul, smul_smul]

private lemma remainder_grad_div (p E : ℂ) (b : L2Z) (hbn : IsNonpositiveFourierSupport b) :
    h1Gradient D.Ω 0 (RF p E b) = h1Value D.Ω (AF p E b + BF p E b) ∧
    h1Gradient D.Ω 1 (RF p E b) = h1Value D.Ω (Complex.I • (AF p E b - BF p E b)) ∧
    h1GradientDivergence D.Ω (AF p E b + BF p E b) (Complex.I • (AF p E b - BF p E b)) =
      (-E) • h1Value D.Ω (VF p E b) := by
  have hprim : ∀ j, h1WirtingerDbar D.Ω (((MF p) ^ (j + 1)) (UF ((JF ^ (j + 1)) b))) =
      h1Value D.Ω (((MF p) ^ (j + 1)) (UF ((JF ^ j) b))) := fun j => by
    rw [h1WirtingerDbar_affine_pow D.hb p _ (j + 1),
      show (JF ^ (j + 1)) b = JF ((JF ^ j) b) by rw [pow_succ', ContinuousLinearMap.mul_apply],
      localConformalHardyH1Extension_wirtingerDbar_primitive D _ (localConformalHardyPrimitive_pow_nonpositive D b hbn j),
      ← h1Value_neumannH1AffineMultiplier_pow D.hb p _ (j + 1)]
  refine ⟨hasSum_lin (h1Gradient D.Ω 0) (h1Value D.Ω) _ _ _ (RF p E b) (AF p E b) (BF p E b)
      (localConformalVekuaRemainder_hasSum D p E b) (localConformalVekuaGradientA_hasSum D p E b)
      (localConformalVekuaGradientB_hasSum D p E b) fun j =>
        clm_smul_add (h1Gradient D.Ω 0) (h1Value D.Ω) _ _ _ _ _ <| by
          rw [grad0_eq_wirt,
            h1WirtingerD_affine_pow_of_antiholomorphic D.hb p _ (localConformalHardyH1Extension_cauchyRiemann D _) j,
            hprim j],
    hasSum_lin_sub (h1Gradient D.Ω 1) (h1Value D.Ω) Complex.I
      _ _ _ (RF p E b) (AF p E b) (BF p E b)
      (localConformalVekuaRemainder_hasSum D p E b) (localConformalVekuaGradientA_hasSum D p E b)
      (localConformalVekuaGradientB_hasSum D p E b) fun j =>
        clm_smul_sub (h1Gradient D.Ω 1) (h1Value D.Ω) _ _ Complex.I _ _ _ <| by
          rw [grad1_eq_wirt,
            h1WirtingerD_affine_pow_of_antiholomorphic D.hb p _ (localConformalHardyH1Extension_cauchyRiemann D _) j,
            hprim j], ?_⟩
  have hBD : h1WirtingerD D.Ω (BF p E b) = (-E / 4) • h1Value D.Ω (VF p E b) :=
    hasSum_lin_smul (h1WirtingerD D.Ω) (h1Value D.Ω) (-E / 4) _ _ (BF p E b) (VF p E b)
      (localConformalVekuaGradientB_hasSum D p E b) (localConformalVekuaH1_hasSum D p E b) fun j =>
        clm_smul_eq (h1WirtingerD D.Ω) (h1Value D.Ω) _ _ _ _ _ _ (physicalVekuaCoeff_succ E j)
          (h1WirtingerD_affine_pow_of_antiholomorphic D.hb p _ (localConformalHardyH1Extension_cauchyRiemann D _) j)
  rw [div_eq_wirt, localConformalVekuaGradientA_apply, map_smul,
    localConformalVekuaH1_wirtingerDbar_primitive D p E b hbn, hBD, ← add_smul, smul_smul,
    show (2 : ℂ) * (-E / 4 + -E / 4) = -E by ring]

include hcoord in
theorem localConformalVekuaH1_normalized_weak_form (p E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (w : NeumannH1 D.Ω) :
    (∑ i : Fin 2, ⟪h1Gradient D.Ω i w, h1Gradient D.Ω i (VF p E b)⟫_ℂ) -
        E * ⟪h1Value D.Ω w, h1Value D.Ω (VF p E b)⟫_ℂ =
      ⟪localConformalDiskHalfTrace D.hR D.F D.hFs D.hL w,
        normalizedConormalPrincipal ((1 - posProj) b) +
        localConformalVekuaNormalizedConormalRemainder D hγ hτ p E b⟫_ℂ := by
  obtain ⟨hgx, hgy, hdiv⟩ := remainder_grad_div D p E b hbn
  have hgreen := h1_conormal_green D.hb D.hL hγ (RF p E b) (AF p E b + BF p E b)
    (Complex.I • (AF p E b - BF p E b)) hgx hgy w
  rw [hdiv, inner_smul_right] at hgreen
  rw [inner_add_right, localConformalVekuaNormalizedConormalRemainder,
    localConformalBoundaryLoad_inner D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC hγ hτ hcoord,
    ← localConformalHardyH1Extension_principal_conormal D b w]
  change _ = _ + ⟪h1BoundaryTrace D.hb D.hL hγ w, h1GradientConormalDensity D.hb D.hL hγ
    (AF p E b + BF p E b) (Complex.I • (AF p E b - BF p E b))⟫_ℂ
  rw [← hgreen]
  simp only [localConformalVekuaRemainder_apply, map_sub, inner_sub_right, Finset.sum_sub_distrib]
  ring

end PhysicalCoordinates

end PolyaNeumann

end
