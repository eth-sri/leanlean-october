module

public import RequestProject.PhysicalDrivenL2Reconstruction
public import RequestProject.PhysicalVolterraNormalization

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set

theorem factorialGauge_inverse_at (z : ℂ) (d : ℕ → ℂ) {C a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ n, ‖d n‖ ≤ C * a ^ n) (k : ℕ) :
    (∑' j : ℕ, z ^ j / (j.factorial : ℂ) * factorialGauge z d (j + k)) = d k := by
  simpa only [factorialGauge, Nat.add_assoc, zero_add] using
    factorialGauge_inverse z (fun n => d (n + k)) (C := C * a ^ k) (a := a) ha
      fun n => (hd (n + k)).trans_eq (by rw [pow_add]; ring)

theorem physicalDrivenGauge_inverse_at (γ : ℝ → ℂ) (E : ℝ) (y : ℝ → Ell2) (θ : ℝ) (k : ℕ) :
    (∑' j : ℕ, physicalDrivenCentered γ θ ^ j / (j.factorial : ℂ) *
      physicalDrivenGauge γ E y (j + k) θ) = physicalDrivenScaledRow E y k θ := by
  simpa only [factorialGauge, physicalDrivenGauge, physicalDrivenGaugeTerm, physicalDrivenPower] using
    factorialGauge_inverse_at (physicalDrivenCentered γ θ) (fun n => physicalDrivenScaledRow E y n θ)
      (C := 2 * ‖y θ‖) (a := ‖physicalDrivenQ E‖) (norm_nonneg _)
      (fun n => (norm_physicalDrivenScaledRow_le E y n θ).trans_eq (by ring)) k

theorem volterraPrimitiveIterate_iterate (a h : ℝ → ℂ) (j k : ℕ) :
    volterraPrimitiveIterate a (volterraPrimitiveIterate a h k) j = volterraPrimitiveIterate a h (j + k) := by
  induction j with
  | zero => simp only [volterraPrimitiveIterate, zero_add]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]; funext θ
    change (∫ s in (0 : ℝ)..θ, a s * volterraPrimitiveIterate a (volterraPrimitiveIterate a h k) j s) = _
    rw [ih]; rfl

theorem physicalDrivenScaledRow_eq_volterraVekua_of_intervalIntegrable
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hγ : ContDiff ℝ 1 γ)
    {E : ℝ} (hE : 0 ≤ E) {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : IntervalIntegrable g volume 0 (2 * Real.pi))
    (k : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    physicalDrivenScaledRow E (physicalDrivenVector W g) k θ =
      (-(E : ℂ) / 4) ^ k *
        (∑' j : ℕ, physicalVekuaCoeff (E : ℂ) j * physicalDrivenCentered γ θ ^ j *
          volterraPrimitiveIterate (fun s => star (deriv γ s))
            (volterraPrimitiveIterate (fun s => star (deriv γ s))
              (physicalDrivenGauge γ E (physicalDrivenVector W g) 0) k) j θ) := by
  rw [← physicalDrivenGauge_inverse_at γ E (physicalDrivenVector W g) θ k, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [physicalDrivenGauge_eq_volterraPrimitiveIterate_of_intervalIntegrable hK hγ hW g hg (j + k) hθ,
    physicalDrivenQ_sq hE, volterraPrimitiveIterate_iterate, physicalVekuaCoeff, pow_add]
  simp only [starRingEnd_apply]; ring

end PolyaNeumann

end
