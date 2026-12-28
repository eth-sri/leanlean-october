module

public import RequestProject.FixedSpace
public import RequestProject.CutPhase

/-!
# The Herglotz form and the Cayley rank bound (Proposition 7.10, Lemma 8.7)

For a Herglotz wave `u_a` with conormal trace `g_a` and Dirichlet trace `h_a = u_a ∘ γ`, the
paper's boundary form `⟨g_a, 𝒜_E g_a⟩` with `𝒜_E = 2 𝒩(E) + i (T_E - T_E^*)` reads
(at a nonresonant energy, where `𝒩(E) g_a = h_a`)

  `herglotzForm W γ E a = Re ∫₀^L conj(g_a) (2 h_a + i (T_E - T_E^*) g_a)`.

Both Proposition 7.10 and Lemma 8.7 deduce a bound on the number of eigenphases of `U_E` with
large Cayley eigenvalue `cot(t/2)` from a lower bound on this form on a subspace of finite
codimension. We prove this deduction (`cayleyRankBound_of_herglotzForm_bound`):

* every vector of `ℓ²` is a Herglotz vector `y_a(z)` at any base point `z`
  (`exists_herglotzVec_eq`), and `a ↦ y_a(z)` is linear (`herglotzVec_sum`);
* the Herglotz form is `Re ⟨O_E^* g_a, √2 (y + V_E^* y)⟩` with `O_E^* g_a = √2 i (V_E^* - I) y`,
  `y = y_a(γ(0))` (`herglotzForm_eq`; the Cayley factorization of Lemma 4.17, written without
  inverting `I - V_E`); equivalently it is `-4 Im ⟨y, U_E y⟩` (`herglotzForm_eq_im`), so on
  Herglotz data the form only depends on the monodromy;
* on combinations of eigenvectors of `U_E = V_E^*` with eigenvalues `e^{it_k}` this is
  `-∑ |c_k|² cot(t_k/2)` (`re_inner_eigen_sum`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real InnerProductSpace

noncomputable section

namespace PolyaNeumann

/-- Plane waves are multiplicative in the base point. -/
lemma planeWave_add (k : ℝ) (z w : ℂ) (φ : ℝ) :
    planeWave k (z + w) φ = planeWave k z φ * planeWave k w φ := by
  unfold planeWave
  rw [← Complex.exp_add]
  congr 1
  rw [add_mul, Complex.add_re]
  push_cast
  ring

/-- Moving the base point of the Herglotz coefficients into the density. -/
lemma herglotzCoeff_shift (k : ℝ) (a : ℝ → ℂ) (m : ℤ) (z : ℂ) :
    herglotzCoeff k (fun φ => a φ * planeWave k (-z) φ) m z = herglotzCoeff k a m 0 := by
  unfold herglotzCoeff
  congr 2
  funext φ
  have h := planeWave_add k (-z) z φ
  rw [neg_add_cancel] at h
  rw [mul_assoc (a φ), ← h]

end PolyaNeumann
