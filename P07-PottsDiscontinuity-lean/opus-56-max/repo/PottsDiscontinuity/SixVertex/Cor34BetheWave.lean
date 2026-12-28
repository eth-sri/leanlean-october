module

public import Mathlib
public import PottsDiscontinuity.BetheAnsatz.Defs

/-!
# Corollary 3.4: regularized Bethe wave at infinite anisotropy

The parameter is `ε = 1/Δ`, and `-ε/2 = (-2Δ)⁻¹`.  The regularized coefficient is
written as a product of factors that extend continuously to `ε = 0`; at zero it is the
leading coefficient from the paper.  The paper labels sites from 1, whereas `State N n`
uses `Fin N` values 0 through `N-1`; the state associated with `(2,4,...,2n)` therefore
has underlying sites `{1,3,...,2n-1}`.
-/

@[expose] public section

open Finset Complex Filter Topology
open scoped BigOperators

namespace PottsDiscontinuity.SixVertex

/-- The number of ordered pairs `k < l` in `Fin n`, equal to `n(n-1)/2`. -/
def cor34_pairCount (n : ℕ) : ℕ := ∑ k : Fin n, (Finset.Ioi k).card

/-- A single amplitude factor after distributing the normalization `(-2Δ)⁻¹` over
one ordered pair. -/
noncomputable def cor34_amplitudeFactor (ε x y : ℝ) : ℂ :=
  BetheAnsatz.z x *
    (1 + ((-ε / 2 : ℝ) *
      (Complex.exp (-(I * x)) + BetheAnsatz.z y)))

/-- The regularized coefficient `(-2Δ)^(-n(n-1)/2) A_σ`, extended to `ε=0`. -/
noncomputable def cor34_normalizedAmplitude {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  (Equiv.Perm.sign σ) *
    ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
      cor34_amplitudeFactor ε (p (σ k)) (p (σ l))

@[simp] theorem cor34_normalizedAmplitude_zero {n : ℕ} (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    cor34_normalizedAmplitude 0 p σ =
      (Equiv.Perm.sign σ : ℤ) *
        ∏ k : Fin n, ∏ _l ∈ Finset.Ioi k,
          BetheAnsatz.z (p (σ k)) := by
  simp [cor34_normalizedAmplitude, cor34_amplitudeFactor]

/-- At nonzero ε, the regularized coefficient is exactly the source coefficient multiplied by
`(-ε/2)^(n(n-1)/2)`. -/
theorem cor34_normalizedAmplitude_eq_scaled_amplitude {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hε : ε ≠ 0) :
    cor34_normalizedAmplitude ε p σ =
      ((-ε / 2 : ℝ) ^ cor34_pairCount n) *
        BetheAnsatz.amplitude (1 / ε) p σ := by
  classical
  let q : ℂ := (-ε / 2 : ℝ)
  have hfactor (x y : ℝ) :
      cor34_amplitudeFactor ε x y =
        q * (BetheAnsatz.z x * BetheAnsatz.scattering (1 / ε) x y) := by
    have hscale : q * (-2 * (1 / ε : ℝ)) = 1 := by
      dsimp [q]
      push_cast
      field_simp [hε]
    change BetheAnsatz.z x *
      (1 + q * (Complex.exp _ + BetheAnsatz.z y)) =
      q * (BetheAnsatz.z x *
        (Complex.exp _ + BetheAnsatz.z y -
          2 * (1 / ε : ℝ)))
    grind
  have hinner (k : Fin n) :
      (∏ l ∈ Finset.Ioi k, q *
        (BetheAnsatz.z (p (σ k)) *
          BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l)))) =
      q ^ (Finset.Ioi k).card *
        ∏ l ∈ Finset.Ioi k,
          (BetheAnsatz.z (p (σ k)) *
            BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) := by
    simp_all [Finset.prod_mul_distrib]
  have houter :
      (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, q *
        (BetheAnsatz.z (p (σ k)) *
          BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l)))) =
      ∏ k : Fin n, (q ^ (Finset.Ioi k).card *
        ∏ l ∈ Finset.Ioi k,
          (BetheAnsatz.z (p (σ k)) *
            BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l)))) := by
    grind
  calc
    cor34_normalizedAmplitude ε p σ =
        (Equiv.Perm.sign σ) *
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k, q *
            (BetheAnsatz.z (p (σ k)) *
              BetheAnsatz.scattering (1 / ε) (p (σ k)) (p (σ l))) := by
      grind [cor34_normalizedAmplitude]
    _ = q ^ cor34_pairCount n *
          ((Equiv.Perm.sign σ) *
            ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
              (BetheAnsatz.z _ *
                BetheAnsatz.scattering _ _ _)) := by
      simp only [cor34_pairCount]
      rw [houter, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    _ = _ := by rfl

/-- The source coordinate tuple `(2,4,...,2n)` as an integer-position function. -/
def cor34_sourceEvenPositions {n : ℕ} : Fin n → ℤ :=
  fun k => (2 * (k.val + 1) : ℕ)

/-- The regularized coordinate Bethe wave.  This is defined at ε=0 by the continuous extension
of each coefficient, so no default branch is used. -/
noncomputable def cor34_normalizedCoordinate {n : ℕ} (ε : ℝ) (p : Fin n → ℝ)
    (x : Fin n → ℤ) : ℂ :=
  ∑ σ : Equiv.Perm _,
    cor34_normalizedAmplitude ε p σ * BetheAnsatz.planeWave p σ x

/-- The regularized coordinate wave is continuous in `(ε,p)`. -/
theorem cor34_normalizedCoordinate_tendsto {n : ℕ} {p : ℝ → Fin n → ℝ}
    (hp : ContinuousAt p 0) (x : Fin n → ℤ) :
    Tendsto (fun ε => cor34_normalizedCoordinate ε (p ε) x) (𝓝 0)
      (𝓝 (cor34_normalizedCoordinate 0 (p 0) x)) := by
  have hF : ContinuousAt (fun q  =>
      cor34_normalizedCoordinate q.1 q.2 x) (0, p 0) := by
    have hAmp (σ : Equiv.Perm _) : Continuous fun q : ℝ × (Fin n → ℝ) =>
        cor34_normalizedAmplitude q.1 q.2 σ := by
      have hprod : Continuous fun q : ℝ × (Fin n → ℝ) =>
          ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
            cor34_amplitudeFactor q.1 (q.2 (σ k)) (q.2 (σ l)) := by
        apply continuous_finsetProd Finset.univ
        intro k hk
        apply continuous_finsetProd _
        intro l hl
        dsimp [cor34_amplitudeFactor, BetheAnsatz.z]
        fun_prop
      have hfun : (fun q  =>
          cor34_normalizedAmplitude q.1 q.2 σ) =
          (fun _  => (Equiv.Perm.sign σ : ℂ)) *
            (fun q : ℝ × (Fin n → ℝ) => ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
              cor34_amplitudeFactor q.1 (q.2 (σ k)) (q.2 (σ l))) := by
        rfl
      rw [hfun]
      fun_prop
    have hsum : Continuous fun q : ℝ × (Fin n → ℝ) =>
        ∑ σ : Equiv.Perm _,
          cor34_normalizedAmplitude q.1 q.2 σ *
            BetheAnsatz.planeWave q.2 σ x := by
      apply continuous_finsetSum Finset.univ
      intro σ hσ
      exact (hAmp σ).mul (by
        dsimp [BetheAnsatz.planeWave]
        fun_prop)
    exact hsum.continuousAt
  have hlim := hF.tendsto.comp (continuousAt_id.tendsto.prodMk_nhds hp)
  assumption

/-- Away from `ε=0`, the regularized coordinate is exactly the source coordinate wave multiplied
by `(-ε/2)^(n(n-1)/2)`. -/
theorem cor34_normalizedCoordinate_eq_scaled_coordinateWave {n : ℕ} (ε : ℝ)
    (p : Fin n → ℝ) (x : Fin n → ℤ) (hε : ε ≠ 0) :
    cor34_normalizedCoordinate ε p x =
      ((-ε / 2 : ℝ) ^ cor34_pairCount n) *
        BetheAnsatz.coordinateWave (1 / ε) p x := by
  grind [cor34_normalizedCoordinate, BetheAnsatz.coordinateWave, cor34_normalizedAmplitude_eq_scaled_amplitude, Finset.mul_sum]

/-- The zero-based state corresponding to the paper's one-based sites `(2,4,...,2n)`. -/
noncomputable def cor34_evenCoordinateState {N n : ℕ} (hN : 2 * n ≤ N) : State N n := by
  let f : Fin n → Fin N := fun k => ⟨2 * k.val + 1, by omega⟩
  have hf : f.Injective := by
    intro i j hij
    grind
  refine ⟨Finset.univ.image f, ?_⟩
  simp_all [Finset.card_image_of_injective]

/-- The state sites are exactly the zero-based indices one less than the source's even tuple. -/
theorem cor34_evenCoordinateState_mem {N n : ℕ} (hN : 2 * n ≤ N) (k : Fin n) :
    ⟨2 * k.val + 1, by omega⟩ ∈ (cor34_evenCoordinateState hN).1 := by
  simp [cor34_evenCoordinateState]

/-- The increasing zero-based positions in this state are `1,3,...,2n-1`; these encode the
one-based source sites `2,4,...,2n`. -/
theorem cor34_evenCoordinateState_positions {N n : ℕ} (hN : 2 * n ≤ N) :
    BetheAnsatz.positions (cor34_evenCoordinateState hN) =
      fun k => ((2 * k.val + 1 : ℕ) : ℤ) := by
  classical
  let x := cor34_evenCoordinateState hN
  let f : Fin n → Fin N := fun k => ⟨2 * k.val + 1, by omega⟩
  have hfmem : ∀ k, f k ∈ x.1 := by
    grind [cor34_evenCoordinateState_mem]
  have horder  :=
    Finset.orderEmbOfFin_unique x.2 hfmem (by
      intro i j hij
      grind)
  funext k
  change (x.1.orderEmbOfFin x.2 k).val = (2 * k.val + 1 : ℤ)
  grind

end PottsDiscontinuity.SixVertex
