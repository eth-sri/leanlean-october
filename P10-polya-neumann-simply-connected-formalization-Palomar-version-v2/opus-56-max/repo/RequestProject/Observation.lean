module

public import RequestProject.BasePoint

/-!
# Injectivity of the observation map on Lipschitz curves (Lemma 10.4)

For a Lipschitz boundary curve with `γ' ≠ 0` almost everywhere and `E > 0`, the
observation map `O_E v = ⟨e₀, W_E(·) v⟩` is injective: if `⟨e₀, W_E(θ) v⟩ = 0` for all
`θ ∈ [0, L]`, then `v = 0`.

The proof follows the paper: writing `f = W_E v`, each row of the transport equation
expresses `f_n'` through `γ' f_{n+1}` and `conj(γ') f_{n-1}`; inductively all coordinates
of `f` vanish, and `v = f(0) = 0`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

/-- The `n`-th coordinate of `C_E(s) g`. -/
lemma transportCoeff_apply_coord (γ : ℝ → ℂ) (E s : ℝ) (g : Ell2) (n : ℕ) :
    (transportCoeff γ E s g : ℕ → ℂ) n =
      (-(Complex.I * (Real.sqrt E : ℂ)) / 2) *
        (deriv γ s * (shiftWeight n * (g : ℕ → ℂ) (n + 1)) +
          conj (deriv γ s) * (shiftN g : ℕ → ℂ) n) := by
  unfold transportCoeff
  rw [← shiftNAdj_eq_adjoint]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, lp.coeFn_smul,
    lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, shiftNAdj_apply]

/-- The rows of the transport equation, in integral form. -/
lemma transport_coord_eq {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) (v : Ell2) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    (W θ v : ℕ → ℂ) n = (v : ℕ → ℂ) n +
      ∫ s in (0 : ℝ)..θ, (transportCoeff γ E s (W s v) : ℕ → ℂ) n := by
  set Φ : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ :=
    (innerSL ℂ (basisVec n)).comp (ContinuousLinearMap.apply ℂ Ell2 v) with hΦ
  have hΦa : ∀ X : Ell2 →L[ℂ] Ell2, Φ X = (X v : ℕ → ℂ) n := fun X => by
    simp [hΦ, basisVec, inner_single]
  have hint := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) hW.1 hθ
  rw [← hΦa, hW.2 θ hθ, map_add, hΦa, ← Φ.intervalIntegral_comp_comm hint]
  simp only [hΦa, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply]

/-- The rows of the transport equation have integrable right-hand sides. -/
lemma transport_coord_intervalIntegrable {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) (v : Ell2) (n : ℕ) :
    IntervalIntegrable (fun s => (transportCoeff γ E s (W s v) : ℕ → ℂ) n) volume 0 (2 * π) := by
  set Φ : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ :=
    (innerSL ℂ (basisVec n)).comp (ContinuousLinearMap.apply ℂ Ell2 v) with hΦ
  have hΦa : ∀ X : Ell2 →L[ℂ] Ell2, Φ X = (X v : ℕ → ℂ) n := fun X => by
    simp [hΦ, basisVec, inner_single]
  have hint := intervalIntegrable_mul_of_continuousOn (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) hW.1 (θ := 2 * π) ⟨by positivity, le_rfl⟩
  have : IntervalIntegrable (fun s => Φ (transportCoeff γ E s * W s)) volume 0 (2 * π) :=
    ⟨Φ.integrable_comp hint.1, Φ.integrable_comp hint.2⟩
  simpa [hΦa] using this

end PolyaNeumann

end
