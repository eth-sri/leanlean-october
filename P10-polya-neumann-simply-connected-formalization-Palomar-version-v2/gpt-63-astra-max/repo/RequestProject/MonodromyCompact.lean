module

public import RequestProject.Area
public import RequestProject.PhaseCount

/-! # Integrate the curvature formula in energy

The derivative extends continuously to zero from the right. Each of the
two integrations preserves compactness, as is seen by passing to the quotient.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real
local notation "L" => (2 * π)
local notation "Op" => (Ell2 →L[ℂ] Ell2)

theorem isCompactOperator_diagN : IsCompactOperator diagN := by
  have h : ∀ v : Ell2, IsCompactOperator
      ((ContinuousLinearMap.toSpanSingleton ℂ v).comp (innerSL ℂ v)) := fun v =>
    (isCompactOperator_id.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ v)).comp_clm
      (innerSL ℂ v)
  exact ((h _).smul (2 : ℂ)).sub (h _)

private lemma in_subspace {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : Submodule ℂ X) (hs : IsClosed (S : Set X)) {a b : ℝ} {f : ℝ → X}
    (hi : IntervalIntegrable f volume a b) (hf : ∀ t, f t ∈ S) : ∫ t in a..b, f t ∈ S := by
  have : IsClosed (S : Set X) := hs
  let p : X →L[ℂ] X ⧸ S := { toLinearMap := S.mkQ, cont := continuous_quot_mk }
  have he (x : X) : p x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  have h := p.intervalIntegral_comp_comm hi
  simpa only [fun t => (he (f t)).mpr (hf t),intervalIntegral.integral_zero, eq_comm (a := (0 : X ⧸ S)), he] using h

private lemma compact_integral {a b : ℝ} {f : ℝ → Op} (hi : IntervalIntegrable f volume a b)
    (hf : ∀ t, IsCompactOperator (f t)) : IsCompactOperator ⇑(∫ t in a..b, f t) :=
  in_subspace (compactOperator (RingHom.id ℂ) Ell2 Ell2) isClosed_setOfPred_isCompactOperator hi hf

lemma continuous_monodromyAt {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) :
    Continuous (monodromyAt γ) := by
  choose Ws hWs using fun E => transport_exists_of_lipschitz γ hK E
  rw [show monodromyAt γ = fun E => star (Ws E (2 * π)) from funext fun E => by
    rw [monodromyAt_eq (hWs E), monodromy, ContinuousLinearMap.star_eq_adjoint]]
  exact continuous_iff_continuousAt.mpr fun E =>
    (tendsto_transport_energy hK hWs E ⟨Real.two_pi_pos.le,le_rfl⟩).star

variable {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → ℝ → Op}

lemma monodromyAt_zero (hK : LipschitzWith K γ) : monodromyAt γ 0 = 1 := by
  obtain ⟨V,h⟩ := transport_exists_of_lipschitz γ hK 0
  have he : V L = 1 := sub_eq_zero.mp (by simpa [transportCoeff,h.zero] using
    (h.lip.ftc_ae h.ae start_mem stop_mem).symm)
  rw [monodromyAt_eq h,monodromy,he,ContinuousLinearMap.adjoint_one]

def velocity (γ : ℝ → ℂ) (W : ℝ → ℝ → Op) (e : ℝ) :=
  (∫ t in (0:ℝ)..L, curvature γ (W e) t) * monodromyAt γ e

lemma continuous_velocity (hK : LipschitzWith K γ) (hw : ∀ E, IsTransport γ E (W E)) :
    Continuous (velocity γ W) := (continuous_curvature hK hw).mul (continuous_monodromyAt hK)

lemma monodromy_integral (hK : LipschitzWith K γ) (hclosed : γ L = γ 0)
    (hw : ∀ E, IsTransport γ E (W E)) (hE : 0 ≤ E) :
    monodromyAt γ E - 1 = ∫ e in (0:ℝ)..E, velocity γ W e := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hE (continuous_monodromyAt hK).continuousOn
    _ ((continuous_velocity hK hw).intervalIntegrable _ _),monodromyAt_zero hK]
  intro t ht
  unfold velocity
  rw [show monodromyAt γ = fun e => monodromy (W e) from funext fun e => monodromyAt_eq (hw e)]
  exact hasDerivAt_monodromy_energy hK hclosed hw ht.1

lemma isCompactOperator_monodromyAt_sub_one (hK : LipschitzWith K γ)
    (hclosed : γ L = γ 0) (hE : 0 ≤ E) : IsCompactOperator ⇑(monodromyAt γ E - 1) := by
  choose W hw using fun e => transport_exists_of_lipschitz γ hK e
  rw [monodromy_integral hK hclosed hw hE]
  refine compact_integral ((continuous_velocity hK hw).intervalIntegrable _ _) fun e =>
    (compact_integral (int_curvature hK (hw e)) ?_).comp_clm _
  exact fun t => ((isCompactOperator_diagN.clm_comp (star (W e t))).comp_clm (W e t)).smul (weight γ t)

end PolyaNeumann
