/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WirtingerMoment
public import DOZZ.FourPoint.Fusion.FullTimeSplit

@[expose] public noncomputable section

section

/-! # Limits of the moments of the softened four-point mass

Along `(εₙ, zₙ) → (0, z₀)` with `z₀ ∉ {0, 1}` and `0 ≤ εₙ ≤ 1`, the expectations of
`I^{-s}` and of the moment fields `−s I^{−s−1} DI` and `s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I`
of the softened four-point mass `I` converge to their values at `(0, z₀)`. The near-root parts
are small in expectation uniformly along the sequence (rooted bound), and the far parts converge
by dominated convergence. The same estimates give bounds on the expectations of the moment fields
that are uniform near `z₀` and in the softening. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The almost sure data at a regular root `z₀`, with an integrable lower bound `Y` of the mass
at all roots within distance `1` of `z₀`. -/
theorem bpz_moment_setup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    ∃ Y : Ω → ℝ, Integrable (Y · ^ (-s)) P ∧
      ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧
        Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
        ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
  /- Almost surely the GMC measure has no atoms, integrates the base weight, and integrates the
four-point weight with root `z₀`. -/
  have bpz_moment_good_ae :
      ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ Integrable (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) ∧
        Integrable (fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) := by
    filter_upwards [gmc_noAtoms_ae P X hX γ hγ hγ2 M hM hMm,
      bpz_fourPoint_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hz0 hz1,
      bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 1 z₀ hz0 hz1] with ω h0 h1 h2
    refine ⟨h0, ?_, ?_⟩
    · have hI1 : Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 1 z₀) (M ω) := by
        refine ⟨(measurable_bpzSoftWeight 1 z₀).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (bpzSoftWeight_nonneg 1 z₀))]
        exact h2
      refine hI1.mono' measurable_bpzBaseWeight.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (bpzBaseWeight_nonneg x)]
      exact le_mul_of_one_le_left (bpzBaseWeight_nonneg x) (by
        refine Real.one_le_rpow ?_ (by positivity)
        rw [one_pow]
        exact le_add_of_nonneg_left (Complex.normSq_nonneg _))
    · have e : bpzSoftWeight γ χ α₁ α₂ α₃ 0 z₀ = fun x => Complex.normSq (x - z₀) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x := by
        funext x
        simp only [bpzSoftWeight, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero]
      exact e.symm ▸ h1
  obtain ⟨Y, -, hYpos, hYint, hYle⟩ := bpz_farBall_lower (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) P X hX hγ hγ2 M hM hMm (R := ‖z₀‖ + 1) (by positivity) hs
  refine ⟨Y, hYint, ?_⟩
  filter_upwards [bpz_moment_good_ae, hYpos]
    with ω hω hY
  obtain ⟨h0, hintw, hint⟩ := hω
  refine ⟨h0, hY, hintw, hint, fun z hz ε hε0 hε1 => ?_⟩
  have hintz := bpzSoft_integrable_near (by positivity) ha1 hε0 hε1 measurable_bpzBaseWeight
    bpzBaseWeight_nonneg hint hintw hz
  refine ⟨hintz, hYle ω z ?_ ε hε0 hε1 hintz⟩
  have := norm_le_norm_add_norm_sub' z z₀
  linarith

/-- Bounds at a fixed softening and root for the first moment field and its far part. -/
theorem bpz_momField1_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hG : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
        ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∀ z : ℂ, ‖z - z₀‖ ≤ min 1 (r / 2) →
        Integrable (fun ω => bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
        Integrable (fun ω => bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z) P ∧
        ∫ ω, ‖bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z -
          bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ∂P ≤
          s * (2 * (γ * χ / 2)) * (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 1 + 2) /
            (2 * (γ * χ / 2) - 1 + 2))) ∧
        ∀ᵐ ω ∂P, ‖bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ≤
          s * (4 * (γ * χ / 2) / r) * Y ω ^ (-s) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨r₀, hr₀, C, hC0, hC⟩ := bpz_near_real_bound P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃
    hs hz0 hz1
  refine ⟨r₀, hr₀, C, hC0, fun r hr hrr ε hε0 hε1 z hz => ?_⟩
  have hz2' := hz.trans (min_le_right _ _)
  obtain ⟨hBint, hB, hnear⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 1)
    (by linarith)
  refine bpz_momField1_near hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr hz2'
    hYint ?_ hnear hBint hB
  filter_upwards [hG] with ω h
  grind

/-- Bounds at a fixed softening and root for the second moment field and its far part. -/
theorem bpz_momField2_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {Y : Ω → ℝ} (hYint : Integrable (Y · ^ (-s)) P)
    (hG : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
        ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
            bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
          Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∀ z : ℂ, ‖z - z₀‖ ≤ min 1 (r / 2) →
        Integrable (fun ω => bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P ∧
        Integrable (fun ω => bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z) P ∧
        ∫ ω, ‖bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z -
          bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ∂P ≤
          (4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
              s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
            (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 2 + 2) /
              (2 * (γ * χ / 2) - 2 + 2))) +
          16 * (γ * χ / 2) ^ 2 * s * (s + 1) / r *
            (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 1 + 2) /
              (2 * (γ * χ / 2) - 1 + 2))) ∧
        ∀ᵐ ω ∂P, ‖bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
            (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z‖ ≤
          (s * (s + 1) * (4 * (γ * χ / 2) / r) ^ 2 +
            s * (4 * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) / r ^ 2)) *
            Y ω ^ (-s) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨r₀, hr₀, C, hC0, hC⟩ := bpz_near_real_bound P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃
    hs hz0 hz1
  refine ⟨r₀, hr₀, C, hC0, fun r hr hrr ε hε0 hε1 z hz => ?_⟩
  have hz2' := hz.trans (min_le_right _ _)
  obtain ⟨hB1int, hB1, hnear1⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 1)
    (by linarith)
  obtain ⟨hB2int, hB2, hnear2⟩ := hC r hr hrr z hz2' ε hε0 hε1 (2 * (γ * χ / 2) - 2)
    (by linarith)
  refine bpz_momField2_near hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr hz2'
    hYint ?_ hnear1 hnear2 hB1int hB1 hB2int hB2
  filter_upwards [hG] with ω h
  grind

/-- Rewriting the second-field bound as a multiple of `(2r)^{2a}`. -/
theorem bpz_mom2_bound_eq {a s C r K₂ : ℝ} (hr : 0 < r) :
    (4 * a ^ 2 * s * (s + 1) + s * K₂) * (C * (2 * Real.pi * (2 * r) ^ (2 * a - 2 + 2) /
        (2 * a - 2 + 2))) +
      16 * a ^ 2 * s * (s + 1) / r * (C * (2 * Real.pi * (2 * r) ^ (2 * a - 1 + 2) /
        (2 * a - 1 + 2))) =
    ((4 * a ^ 2 * s * (s + 1) + s * K₂) * (C * (2 * Real.pi) / (2 * a - 2 + 2)) +
      32 * a ^ 2 * s * (s + 1) * (C * (2 * Real.pi) / (2 * a - 1 + 2))) *
        (2 * r) ^ (2 * a - 2 + 2) := by
  conv_lhs => rhs; rhs; rhs; lhs; rhs; equals (2 * r) ^ (2 * a - 2 + 2) * (2 * r) =>
    conv_lhs => arg 2; equals (2 * a - 2 + 2) + 1 => ring
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  field_simp
  ring

/-- Convergence of the first moment field along `(εₙ, zₙ) → (0, z₀)`. -/
theorem bpz_tendsto_momField1_gmc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField1 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P)) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  obtain ⟨r₀, hr₀, C, hC0, hQ⟩ := bpz_momField1_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint (hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩)
  refine bpz_tendsto_integral_of_approx fun η hη => ?_
  obtain ⟨r, hr, hrr, hrη⟩ := bpz_exists_small_radius
    (K := s * (2 * (γ * χ / 2)) * (C * (2 * Real.pi) / (2 * (γ * χ / 2) - 1 + 2)))
    (p := 2 * (γ * χ / 2) - 1 + 2) (by linarith) hr₀ hη
  have hbound : s * (2 * (γ * χ / 2)) * (C * (2 * Real.pi * (2 * r) ^ (2 * (γ * χ / 2) - 1 + 2) /
      (2 * (γ * χ / 2) - 1 + 2))) ≤ η := by
    refine le_of_eq_of_le ?_ hrη
    ring
  refine ⟨fun n ω => bpzMomField1 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) (zs n),
    fun ω => bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z₀,
    bpz_tendsto_momField1_far hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr
      hYint (hG.mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun z hz ε h0 h1 => (h.2.2.2.2 z hz ε h0 h1).2⟩) hε0 hε1 hε hz, ?_, ?_⟩
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
    (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr _ (hε0 n) (hε1 n) _ hn
    exact ⟨h1, h2, h3.trans hbound⟩
  · obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr 0 le_rfl zero_le_one z₀ (by
      rw [sub_self, norm_zero]
      exact le_min zero_le_one (by positivity))
    exact ⟨h1, h2, h3.trans hbound⟩

/-- Convergence of the second moment field along `(εₙ, zₙ) → (0, z₀)`. -/
theorem bpz_tendsto_momField2_gmc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) {εs : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ εs n) (hε1 : ∀ n, εs n ≤ 1)
    (hε : Tendsto εs atTop (𝓝 0)) {zs : ℕ → ℂ} (hz : Tendsto zs atTop (𝓝 z₀)) :
    Tendsto (fun n => ∫ ω, bpzMomField2 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) (zs n) ∂P) atTop
      (𝓝 (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P)) := by
  have ha : 0 < γ * χ / 2 := by positivity
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  obtain ⟨r₀, hr₀, C, hC0, hQ⟩ := bpz_momField2_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint (hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩)
  refine bpz_tendsto_integral_of_approx fun η hη => ?_
  obtain ⟨r, hr, hrr, hrη⟩ := bpz_exists_small_radius
    (K := (4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
        s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
          (C * (2 * Real.pi) / (2 * (γ * χ / 2) - 2 + 2)) +
      32 * (γ * χ / 2) ^ 2 * s * (s + 1) * (C * (2 * Real.pi) / (2 * (γ * χ / 2) - 1 + 2)))
    (p := 2 * (γ * χ / 2) - 2 + 2) (by linarith) hr₀ hη
  have hbound := (bpz_mom2_bound_eq
    hr).le.trans hrη
  refine ⟨fun n ω => bpzMomField2 (γ * χ / 2) s (εs n) (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) (zs n),
    fun ω => bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (fun x => if r ≤ ‖x - z₀‖ then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0) (M ω) z₀,
    bpz_tendsto_momField2_far hMm ha ha1 hs measurable_bpzBaseWeight bpzBaseWeight_nonneg hr
      hYint (hG.mono fun ω h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun z hz ε h0 h1 => (h.2.2.2.2 z hz ε h0 h1).2⟩) hε0 hε1 hε hz, ?_, ?_⟩
  · filter_upwards [((tendsto_iff_norm_sub_tendsto_zero.mp hz).eventually
    (ge_mem_nhds (lt_min one_pos (half_pos hr))))] with n hn
    obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr _ (hε0 n) (hε1 n) _ hn
    exact ⟨h1, h2, h3.trans hbound⟩
  · obtain ⟨h1, h2, h3, -⟩ := hQ r hr hrr 0 le_rfl zero_le_one z₀ (by
      rw [sub_self, norm_zero]
      exact le_min zero_le_one (by positivity))
    exact ⟨h1, h2, h3.trans hbound⟩

end DOZZ.Proofs

end

section

/-! # Two derivatives of the negative moment of the four-point mass

Off the roots `0` and `1`, the negative moment `z ↦ E[I(z)^{-s}]` of the four-point mass is twice
differentiable, with first and second derivatives the expectations of the moment fields at
`ε = 0`, and the second derivative is continuous. The softened moments (`ε > 0`) are
differentiable with the softened moment fields as derivatives; these converge locally uniformly
bounded to the unsoftened ones, which are continuous. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The plane without the roots `0` and `1` is open. -/
theorem bpz_isOpen_regularPlane : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  have : {z : ℂ | z ≠ 0 ∧ z ≠ 1} = {z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1} := rfl
  exact isOpen_ne.inter isOpen_ne

/-- Bounds on the expectations of the moment fields, uniform near `z₀` and in the softening. -/
theorem bpz_momField_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ z : ℂ, ‖z - z₀‖ < ρ →
      ‖∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P‖ ≤ K ∧
      ‖∫ ω, bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P‖ ≤ K := by
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
  have hG' : ∀ᵐ ω ∂P, (∀ x, M ω {x} = 0) ∧ 0 < Y ω ∧
      ∀ z : ℂ, ‖z - z₀‖ ≤ 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) *
          bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) ∧
        Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z :=
    hG.mono fun ω h => ⟨h.1, h.2.1, h.2.2.2.2⟩
  obtain ⟨r₁, hr₁, C₁, -, hQ1⟩ := bpz_momField1_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint hG'
  obtain ⟨r₂, hr₂, C₂, -, hQ2⟩ := bpz_momField2_bounds P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂
    hα₃ hs hz0 hz1 hYint hG'
  -- an abstract bound: `‖∫ F‖ ≤ ∫ ‖F - G‖ + c ∫ Y^{-s}`
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F G : Ω → E) (c : ℝ), Integrable F P → Integrable G P →
      (∀ᵐ ω ∂P, ‖G ω‖ ≤ c * Y ω ^ (-s)) →
      ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω - G ω‖ ∂P + c * ∫ ω, Y ω ^ (-s) ∂P := by
    intro E _ _ _ F G c hF hG hb
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine le_of_le_of_eq (b := ∫ ω, (‖F ω - G ω‖ + c * Y ω ^ (-s)) ∂P) ?_ ?_
    · refine integral_mono_ae hF.norm ((hF.sub hG).norm.add (hYint.const_mul c)) ?_
      filter_upwards [hb] with ω h
      calc ‖F ω‖ = ‖(F ω - G ω) + G ω‖ := by simp
        _ ≤ ‖F ω - G ω‖ + ‖G ω‖ := norm_add_le _ _
        _ ≤ ‖F ω - G ω‖ + c * Y ω ^ (-s) := add_le_add le_rfl h
    have hi1 : Integrable (fun ω => ‖F ω - G ω‖) P := (hF.sub hG).norm
    have hi2 : Integrable (c * Y · ^ (-s)) P := hYint.const_mul c
    rw [integral_add hi1 hi2, integral_const_mul]
  refine ⟨min (min 1 (r₁ / 2)) (min 1 (r₂ / 2)), lt_min (lt_min one_pos (half_pos hr₁))
    (lt_min one_pos (half_pos hr₂)), max
      (s * (2 * (γ * χ / 2)) * (C₁ * (2 * Real.pi * (2 * r₁) ^ (2 * (γ * χ / 2) - 1 + 2) /
        (2 * (γ * χ / 2) - 1 + 2))) + s * (4 * (γ * χ / 2) / r₁) * ∫ ω, Y ω ^ (-s) ∂P)
      ((4 * (γ * χ / 2) ^ 2 * s * (s + 1) +
          s * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2))) *
        (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 2 + 2) /
          (2 * (γ * χ / 2) - 2 + 2))) +
        16 * (γ * χ / 2) ^ 2 * s * (s + 1) / r₂ *
          (C₂ * (2 * Real.pi * (2 * r₂) ^ (2 * (γ * χ / 2) - 1 + 2) /
            (2 * (γ * χ / 2) - 1 + 2))) +
        (s * (s + 1) * (4 * (γ * χ / 2) / r₂) ^ 2 +
          s * (4 * (4 * (γ * χ / 2) * (1 - γ * χ / 2) + 2 * (γ * χ / 2)) / r₂ ^ 2)) *
          ∫ ω, Y ω ^ (-s) ∂P), fun ε hε0 hε1 z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hQ1 r₁ hr₁ le_rfl ε hε0 hε1 z (hz.le.trans (min_le_left _ _))
    refine (key _ _ _ h1 h2 h4).trans (le_trans ?_ (le_max_left _ _))
    gcongr
  · obtain ⟨h1, h2, h3, h4⟩ := hQ2 r₂ hr₂ le_rfl ε hε0 hε1 z (hz.le.trans (min_le_right _ _))
    refine (key _ _ _ h1 h2 h4).trans (le_trans ?_ (le_max_right _ _))
    gcongr

/-- Sequential continuity at regular roots gives continuity on the regular plane. -/
theorem bpz_continuousOn_of_seq {F : Type*} [TopologicalSpace F] {g : ℂ → F}
    (h : ∀ z₀ : ℂ, z₀ ≠ 0 → z₀ ≠ 1 → ∀ zs : ℕ → ℂ, Tendsto zs atTop (𝓝 z₀) →
      Tendsto (fun n => g (zs n)) atTop (𝓝 (g z₀))) :
    ContinuousOn g {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  exact tendsto_nhds_iff_seq_tendsto.mpr (h z₀ hz₀.1 hz₀.2)

/-- The expectation of the second moment field at `ε = 0` is continuous on the regular plane. -/
theorem bpz_continuousOn_momField2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun z => ∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  bpz_continuousOn_of_seq fun _ hz0 hz1 _ hzs =>
    bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs hz0 hz1
      (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds hzs

/-- The softening parameters `1/(n+1)`. -/
theorem bpz_softSeq_props :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧ (∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine ⟨fun n => by positivity, fun n => ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  bound

/-- Derivatives of the softened moments, at a regular root. -/
theorem bpz_hasFDerivAt_softMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (M ω) z ^ (-s) ∂P)
      (∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ ∧
    HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
      (∫ ω, bpzMomField2 (γ * χ / 2) s ε (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z₀ ∂P) z₀ := by
  obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le
    hz0 hz1
  have hw := measurable_bpzBaseWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
  have hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal (γ * χ / 2) ε
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := fun z =>
    ((bpz_measurable_softMassReal _ ε hw z).comp hMm).aestronglyMeasurable
  have hmeasD : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassDeriv (γ * χ / 2) ε
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z) P := fun z =>
    ((bpz_stronglyMeasurable_softMassDeriv _ ε hw z).comp_measurable hMm).aestronglyMeasurable
  have hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ (γ * χ / 2) *
      bpzBaseWeight γ χ α₁ α₂ α₃ x) (M ω) := by
    filter_upwards [hG] with ω h
    exact (h.2.2.2.2 z₀ (by simp) ε hε.le hε1).1
  have hYpos := hG.mono fun ω h => h.2.1
  have hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal (γ * χ / 2) ε
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z := by
    filter_upwards [hG] with ω h z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact (h.2.2.2.2 z hz.le ε hε.le hε1).2
  exact ⟨hasFDerivAt_bpzSoftMoment M hε hs hw bpzBaseWeight_nonneg hmeasI (hmeasD z₀) hint
      hYpos hlow hYint,
    hasFDerivAt_bpzSoftMomentDeriv M hε hs hw bpzBaseWeight_nonneg hmeasI
      (fun z _ => hmeasD z) ((bpz_stronglyMeasurable_softMassDeriv2 _ ε hw z₀).comp_measurable hMm).aestronglyMeasurable hint hYpos hlow hYint⟩

/-- **Two derivatives of the negative moment.** On the regular plane, `z ↦ E[I(z)^{-s}]` has
derivative the expectation of the first moment field, which in turn has derivative the
expectation of the second moment field. -/
theorem bpz_hasFDerivAt_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {s : ℝ} (hs : 0 < s) :
    (∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (M ω) z ^ (-s) ∂P)
        (∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z) ∧
    (∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      HasFDerivAt (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
        (∫ ω, bpzMomField2 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) z) := by
  /- The expectation of the first moment field at `ε = 0` is continuous on the regular plane. -/
  have bpz_continuousOn_momField1 :
      ContinuousOn (fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
        (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) {z : ℂ | z ≠ 0 ∧ z ≠ 1} := bpz_continuousOn_of_seq fun _ hz0 hz1 _ hzs =>
    bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz0 hz1
      (fun _ => le_rfl) (fun _ => zero_le_one) tendsto_const_nhds hzs
  obtain ⟨hεpos, hεle, hεlim⟩ := bpz_softSeq_props
  have hbd : ∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1}, ∃ r > 0, ∃ C : ℝ, ∀ n : ℕ, ∀ w ∈ Metric.ball z r,
      ‖∫ ω, bpzMomField1 (γ * χ / 2) s (1 / (n + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C ∧
      ‖∫ ω, bpzMomField2 (γ * χ / 2) s (1 / (n + 1)) (bpzBaseWeight γ χ α₁ α₂ α₃)
          (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) w ∂P‖ ≤ C := by
    intro z hz
    obtain ⟨ρ, hρ, K, hK⟩ := bpz_momField_uniform P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃
      hs.le hz.1 hz.2
    refine ⟨ρ, hρ, K, fun n w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    exact hK _ (hεpos n).le (hεle n) w hw
  have h1 := bpz_hasFDerivAt_of_tendsto_deriv (U := {z : ℂ | z ≠ 0 ∧ z ≠ 1})
    (f := fun n z => ∫ ω, bpzSoftMassReal (γ * χ / 2) (1 / (n + 1))
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-s) ∂P)
    (f' := fun n z => ∫ ω, bpzMomField1 (γ * χ / 2) s (1 / (n + 1))
      (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
    bpz_isOpen_regularPlane
    (fun n z hz => (bpz_hasFDerivAt_softMoments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs
      (hεpos n) (hεle n) hz.1 hz.2).1)
    (fun z hz => by
        obtain ⟨Y, hYint, hG⟩ := bpz_moment_setup P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1 hz.2
        refine bpz_tendsto_mom0 hMm (by positivity) ha1 hs.le measurable_bpzBaseWeight bpzBaseWeight_nonneg hYint ?_
          (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds
        filter_upwards [hG] with ω h
        grind)
    (fun z hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => by
      obtain ⟨r, hr, C, hC⟩ := hbd z hz
      exact ⟨r, hr, C, fun n w hw => (hC n w hw).1⟩)
    (bpz_continuousOn_momField1)
  have h2 := bpz_hasFDerivAt_of_tendsto_deriv (U := {z : ℂ | z ≠ 0 ∧ z ≠ 1})
    (f := fun n z => ∫ ω, bpzMomField1 (γ * χ / 2) s (1 / (n + 1))
      (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
    (f' := fun n z => ∫ ω, bpzMomField2 (γ * χ / 2) s (1 / (n + 1))
      (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P)
    bpz_isOpen_regularPlane
    (fun n z hz => (bpz_hasFDerivAt_softMoments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs
      (hεpos n) (hεle n) hz.1 hz.2).2)
    (fun z hz => bpz_tendsto_momField1_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => bpz_tendsto_momField2_gmc P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le hz.1
      hz.2 (fun n => (hεpos n).le) hεle hεlim tendsto_const_nhds)
    (fun z hz => by
      obtain ⟨r, hr, C, hC⟩ := hbd z hz
      exact ⟨r, hr, C, fun n w hw => (hC n w hw).2⟩)
    (bpz_continuousOn_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le)
  exact ⟨h1, h2⟩

end DOZZ.Proofs

end

section

/-! # The reduced four-point function: versions, moments and derivatives

* A measurable version of the GMC measure is a GMC measure with the same reduced function.
* Off `0` and `1`, the reduced function `T` is `K E[I^{-s}]` with
  `K = 2 μ^{-s} Γ(s)/γ`, `I` the degenerate four-point mass and `s` the Seiberg exponent.
* `T` is twice continuously differentiable off `0` and `1`, and its Wirtinger derivatives are
  `K` times the Wirtinger functionals of the expectations of the moment fields. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- An almost sure version of a GMC measure, with finite values, is a GMC measure. -/
theorem bpz_isGMCOf_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
    {M N : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hNfin : ∀ ω, IsFiniteMeasure (N ω))
    (hMN : ∀ᵐ ω ∂P, M ω = N ω) : IsGMCOf P X γ N := by
  obtain ⟨-, Xc, hXc, hconv⟩ := hM
  refine ⟨hNfin, Xc, hXc, fun f => TendstoInMeasure.congr_right ?_ (hconv f)⟩
  filter_upwards [hMN] with ω h
  rw [h]

/-- The reduced function only depends on the almost sure class of the measure. -/
theorem bpz_fourPointT_congr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : Ω → Measure ℂ} (hMN : ∀ᵐ ω ∂P, M ω = N ω) (μ α₀ : ℝ) (z : ℂ) :
    fourPointT P M γ μ α₀ α₁ α₂ α₃ z = fourPointT P N γ μ α₀ α₁ α₂ α₃ z := by
  unfold fourPointT
  have h : (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
      (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P) =
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (N ω) ![α₀, α₁, α₂] ![z, 0, 1] α₃)
        (-fourPointSExp γ α₀ α₁ α₂ α₃) ∂P :=
    lintegral_congr_ae (hMN.mono fun ω h => by simp [h])
  rw [h]

/-- Off `0` and `1`, the reduced function is `K E[I^{-s}]`. -/
theorem bpz_fourPointT_eq_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (μ : ℝ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ * Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) *
        ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^
          (-fourPointSExp γ (-χ) α₁ α₂ α₃) ∂P := by
  rw [fourPointT_eq_bpzMass P X hX hγ hγ2 M hM μ z]
  congr 1
  have hmeas : AEStronglyMeasurable (fun ω => bpzSoftMassReal (γ * χ / 2) 0
      (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃)) P :=
    (((bpz_measurable_softMassReal _ 0 measurable_bpzBaseWeight z).comp hMm).pow_const
      _).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[P] fun ω => bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
      (M ω) z ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) :=
    Eventually.of_forall fun ω => Real.rpow_nonneg (bpzSoftI_nonneg 0 _ z) _
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [bpzMass_pos_ae P X hX hγ hγ2 M hM 0 le_rfl zero_le_one z,
    bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω hpos hfin
  have hI : bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z =
      (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z).toReal := bpzSoftI_eq_toReal 0 _ z
  rw [hI, ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne),
    ENNReal.ofReal_toReal hfin.ne]
  rfl

/-- **Regularity of the reduced function.** Off `0` and `1` the reduced function is `C²`, and its
Wirtinger derivatives are `K` times the Wirtinger functionals of the expectations of the moment
fields. -/
theorem bpz_fourPointT_contDiff_wirtinger {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (ha1 : γ * χ / 2 ≤ 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 0 < fourPointSExp γ (-χ) α₁ α₂ α₃) (μ : ℝ) :
    ContDiffOn ℝ 2 (fun z => fourPointT P M γ μ (-χ) α₁ α₂ α₃ z) {z : ℂ | z ≠ 0 ∧ z ≠ 1} ∧
    ∀ z ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1},
      wirtingerZ (fun w => (fourPointT P M γ μ (-χ) α₁ α₂ α₃ w : ℂ)) z =
        ((2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ *
          Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) : ℝ) : ℂ) *
          bpzWirtL (∫ ω, bpzMomField1 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0
            (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) ∧
      wirtingerZ (wirtingerZ (fun w => (fourPointT P M γ μ (-χ) α₁ α₂ α₃ w : ℂ))) z =
        ((2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ *
          Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) : ℝ) : ℂ) *
          bpzWirt2L (∫ ω, bpzMomField2 (γ * χ / 2) (fourPointSExp γ (-χ) α₁ α₂ α₃) 0
            (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P) := by
  set s := fourPointSExp γ (-χ) α₁ α₂ α₃ with hs_def
  set K : ℝ := 2 * μ ^ (-s) / γ * Real.Gamma s with hK
  set F0 : ℂ → ℝ := fun z => ∫ ω, bpzSoftMassReal (γ * χ / 2) 0 (bpzBaseWeight γ χ α₁ α₂ α₃)
    (M ω) z ^ (-s) ∂P with hF0
  set F1 : ℂ → ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField1 (γ * χ / 2) s 0
    (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P with hF1
  set F2 : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => ∫ ω, bpzMomField2 (γ * χ / 2) s 0
    (bpzBaseWeight γ χ α₁ α₂ α₃) (bpzBaseWeight γ χ α₁ α₂ α₃) (M ω) z ∂P with hF2
  set U : Set ℂ := {z : ℂ | z ≠ 0 ∧ z ≠ 1} with hU
  have hUo := bpz_isOpen_regularPlane
  obtain ⟨hd1, hd2⟩ := bpz_hasFDerivAt_moments P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs
  have hTd : ∀ z ∈ U, HasFDerivAt (fun w => fourPointT P M γ μ (-χ) α₁ α₂ α₃ w) (K • F1 z) z := by
    intro z hz
    refine ((hd1 z hz).const_mul K).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hz] with w hw using (fun z hz =>
      bpz_fourPointT_eq_moment P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ μ hz.1 hz.2) w hw
  have hD : ∀ z ∈ U, HasFDerivAt (K • F1 ·) (K • F2 z) z := fun z hz =>
    (hd2 z hz).const_smul K
  refine ⟨bpz_contDiffOn_two_of hUo hTd hD ((bpz_continuousOn_momField2 P X hX hγ hγ2 M hM hMm hχ ha1 hα₁ hα₂ hα₃ hs.le).const_smul K), fun z hz => ⟨?_, ?_⟩⟩
  · simp [bpz_wirtingerZ_ofReal (hTd z hz), bpzWirtL_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  · simp [bpz_wirtingerZ_wirtingerZ_ofReal hUo hz hTd (hD z hz), bpzWirt2L_apply, smul_apply,
      smul_eq_mul, Complex.ofReal_mul]
    ring

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The BPZ equation for the degenerate four-point function

For a degenerate insertion `χ ∈ {γ/2, 2/γ}` the reduced four-point function
`T(z) = 2 μ^{-s} Γ(s) γ⁻¹ E[I(z)^{-s}]` is `C²` off `0` and `1` and solves the Gauss equation with
the parameters `A`, `B`, `C` of [KRV, (defabcfirst)]. The proof combines

* the regularity of the negative moment and the Wirtinger forms of its derivatives
  (`∂T = -s K a E₁`, `∂²T = s(s+1) K a² D₂ - s K a(a-1) D₁`);
* the Ward identity for the test function `g(x) = x(x - 1)/(z - x)`, whose four real components
  combine into `c₀ J + c₁ E₁ + (1 - a) z(z-1) D₁ = (s+1)(γ²/4)(J - z(z-1) D₂)`;
* the coefficient algebra, which uses `χ² - χ Q + 1 = 0` and `(1 - a)(γ² - 4a) = 0`.

The GMC measure is first replaced by a measurable version, which has the same reduced function. -/

/-- **The BPZ equation** (proof of `DOZZ.degenerateFourPoint_BPZ`): for either degenerate
insertion, the reduced function `T` satisfies the Wirtinger form of the Gauss equation with the
parameters of [KRV, (defabcfirst)]. -/
theorem _root_.DOZZ.degenerateFourPoint_BPZ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ χ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hχ : χ = γ / 2 ∨ χ = 2 / γ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + χ < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    IsRealGaussSolution
      (gaussParameterA γ χ α₁ α₂ α₃)
      (gaussParameterB γ χ α₁ α₂ α₃)
      (gaussParameterC γ χ α₁)
      (fun z => fourPointT P M γ μ (-χ) α₁ α₂ α₃ z) := by
  let _ := hμ
  obtain ⟨N, hNm, hNfin, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ₂ M hM
  rw [funext fun z => bpz_fourPointT_congr P hMN μ (-χ) z]
  /- The BPZ equation, for a measurable GMC measure. -/
  have hM : IsGMCOf P X γ N := bpz_isGMCOf_congr hM hNfin hMN
  have hχpos : 0 < χ := by
    rcases hχ with rfl | rfl
    · positivity
    · positivity
  have ha1 : γ * χ / 2 ≤ 1 := by
    rcases hχ with rfl | rfl
    · nlinarith
    · grind
  have hspos : 0 < fourPointSExp γ (-χ) α₁ α₂ α₃ := div_pos (by linarith) hγ
  obtain ⟨hC2, hW⟩ := bpz_fourPointT_contDiff_wirtinger P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁
    hα₂ hα₃ hspos μ
  refine ⟨hC2, fun z hz => ?_⟩
  obtain ⟨hW1, hW2⟩ := hW z hz
  obtain ⟨-, hE1⟩ := bpz_wirtL_momField1_zero P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃
    hspos.le hz.1 hz.2
  obtain ⟨-, hD⟩ := bpz_wirt2L_momField2_zero P X hX hγ hγ₂ N hM hNm hχpos ha1 hα₁ hα₂ hα₃
    hspos.le hz.1 hz.2
  have hL := bpz_wardLHS_combination P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ hspos.le hz.1 hz.2
  simp only [bpzWardLHS_eq_wardRHS P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ hspos.le hz.1 hz.2] at hL
  have hward := hL.symm.trans (bpz_wardRHS_combination P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ hspos.le hz.1 hz.2)
  refine bpz_gauss_of_ward hγ hχ hz.1 hz.2
    (2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ * Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃))
    (bpzMomJ P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z)
    (fourPointT P N γ μ (-χ) α₁ α₂ α₃ z)
    (bpzMomE1 P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z)
    (bpzMomD1 P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z)
    (bpzMomD2 P N γ χ α₁ α₂ α₃ (fourPointSExp γ (-χ) α₁ α₂ α₃) z)
    _ _ (bpz_fourPointT_eq_moment P X hX hγ hγ₂ N hM hNm hχpos hα₁ hα₂ hα₃ μ hz.1 hz.2) ?_ ?_ hward
  · rw [hW1, hE1]
    push_cast
    ring
  · rw [hW2, hD]
    push_cast
    ring

/-! # The unreflected `γ/2` formula: reduction to the shift relation

With `a, b, c` the Gauss parameters at `χ = γ/2`, `C∓ = C(α₁ ∓ γ/2, α₂, α₃)` and
`ρ = gaussCoefficientRatio a b c`, the diagonal classification at `χ = γ/2` reads
`T = C₋ (|F₋|² + ρ |F₊|²)` on the cut plane. The unreflected formula is then equivalent to the
shift relation `ρ C₋ = -μ Re(planar constant) C₊`.

On the KRV interval `γ/2 + 1/γ < α₁ < 2/γ` (nonempty when `γ² < 2`) the shift relation follows by
comparing the diagonal formula along `t ↓ 0` with the restricted fusion expansion
`T(t) = C₋ + B t^κ + o(t^κ)`, `κ = γ(Q - α₁) < 1`: there `|F₋(t)|² = 1 + O(t)` and
`|F₊(t)|² = t^κ |H'(t)|²` with `H'(0) = 1`. -/

/-- The parameter `c` at `χ = γ/2` is `1 - κ/2` with `κ = γ(Q - α₁)`. -/
theorem bpz_gaussParameterC_half (γ α₁ : ℝ) :
    2 * (1 - gaussParameterC γ (γ / 2) α₁) = γ * (Q γ - α₁) := by
  unfold gaussParameterC
  ring

/-- `0 < c < 1` at `χ = γ/2` on the unreflected interval. -/
theorem bpz_gaussParameterC_half_mem {γ α₁ : ℝ} (hγ : 0 < γ) (hαlo : γ / 2 < α₁)
    (hαhi : α₁ < 2 / γ) :
    0 < gaussParameterC γ (γ / 2) α₁ ∧ gaussParameterC γ (γ / 2) α₁ < 1 := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  unfold gaussParameterC
  rw [hQ]
  have h1 : γ / 2 * (2 / γ + γ / 2 - α₁) = 1 + γ / 2 * (γ / 2 - α₁) := by
    field_simp
    ring
  constructor
  · nlinarith
  · nlinarith

/-- A real number `> 0` is not a nonpositive integer, as a complex number. -/
theorem bpz_ne_neg_nat_of_pos {c : ℝ} (hc : 0 < c) : ∀ n : ℕ, (c : ℂ) ≠ -n := by
  intro n h
  have h' : c = -n := by exact_mod_cast h
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Reduction.** The diagonal formula at `χ = γ/2` and the shift relation give the unreflected
formula. -/
theorem bpz_unreflected_of_shift {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ)
    (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2))
    (hshift : gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃) :
    ∀ z ∈ gaussCutPlane,
      fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
        structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
            ‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
            structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
                (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 := by
  grind

/-- `(φ(t) - φ(0))/t^κ → 0` as `t ↓ 0` for `φ` differentiable at `0` and `κ < 1`. -/
theorem bpz_tendsto_sub_div_rpow {φ : ℝ → ℝ} {κ : ℝ} (hκ : κ < 1) (hφ : DifferentiableAt ℝ φ 0) :
    Tendsto (fun t => (φ t - φ 0) / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
  have hslope : Tendsto (fun t => (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 (deriv φ 0)) := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hφ.hasDerivAt.tendsto_slope_zero_right
  have hpow : Tendsto (fun t : ℝ => t ^ (1 - κ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact h0.rpow_const_nhds_zero (by linarith)
  have hprod := hslope.mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  field_simp
  rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]

/-- **The shift relation on the KRV interval.** -/
theorem bpz_shift_restricted {Ω : Type*} [MeasurableSpace Ω] {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγsq : γ ^ 2 < 2) (hμ : 0 < μ)
    (hαlo : γ / 2 + 1 / γ < α₁) (hαhi : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) α₁ α₂ α₃ z =
      structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ *
        (‖gaussFMinus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃) (gaussParameterB γ (γ / 2) α₁ α₂ α₃)
            (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2 +
          gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
            ‖gaussFPlus H (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
              (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  /- Restricted fusion of [KRV-local]: signed rooting and scaling give the collision asymptotic on
the restricted range. -/
  have gammaHalf_KRV_restricted_fusion :
      let κ := γ * (Q γ - α₁)
        ∃ r : ℂ → ℝ,
          (∀ z, fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ +
              (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
                structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ *
                  (‖z‖ ^ κ : ℝ) + r z) ∧
            Tendsto (fun z => r z / ‖z‖ ^ κ)
              (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
    intro κ
    have hγ2 : γ < 2 := by nlinarith
    let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
    let B := 2 * μ ^ (-p) / γ * Real.Gamma p
    let C := (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re) *
      structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃
    let F := fourPointT P M γ μ (-γ / 2) α₁ α₂ α₃
    let C₀ := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃
    have hse : fourPointSExp γ (-γ / 2) α₁ α₂ α₃ = p := by
      unfold fourPointSExp p
      congr 1
      ring
    have hzero : F 0 = C₀ := by
      simpa only [F, C₀, neg_div] using fourPointT_zero_eq_structureConstant P X M γ μ _ α₁ α₂ α₃
        hγ hγ2 hμ (by unfold Q; linarith) hα₂ hα₃ (by linarith) hX hM
    have hnorm := (tendsto_const_nhds (x := B)).mul
      (fusion_massDifference_normalized_tendsto P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hαlo hαhi hα₂ hα₃ p (div_pos (by linarith) hγ).le)
    rw [fusion_normalized_rootedCoefficient P X hX γ hγ hγ2 M hM μ α₁ α₂ α₃ hμ hs] at hnorm
    have hlim : Tendsto (fun z => (F z - C₀) / ‖z‖ ^ κ)
        (nhdsWithin 0 {0}ᶜ) (nhds C) := by
      apply hnorm.congr'
      apply Eventually.of_forall
      intro z
      simp only [← hzero, F, fourPointT, hse, ENNReal.rpow_eq_pow]
      ring
    refine ⟨fun z => F z - C₀ - C * ‖z‖ ^ κ, ?_, ?_⟩
    · intro z
      ring
    · have h := hlim.sub (tendsto_const_nhds (x := C))
      simp only [sub_self] at h
      have hsfilter : {z : ℂ | z ≠ 0} = {0}ᶜ := by ext z; simp
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (by assumption)) _).ne']
  set a := gaussParameterA γ (γ / 2) α₁ α₂ α₃ with ha
  set b := gaussParameterB γ (γ / 2) α₁ α₂ α₃ with hb
  set c := gaussParameterC γ (γ / 2) α₁ with hc
  set ρ := gaussCoefficientRatio a b c with hρ
  set Cm := structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ with hCm
  set B := -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
    structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ with hB
  set κ := γ * (Q γ - α₁) with hκ
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hκ1 : κ < 1 := by
    have h : γ * α₁ > γ * (γ / 2 + 1 / γ) := mul_lt_mul_of_pos_left hαlo hγ
    have e : γ * (γ / 2 + 1 / γ) = γ ^ 2 / 2 + 1 := by field_simp
    have e2 : κ = 2 + γ ^ 2 / 2 - γ * α₁ := by rw [hκ, hQ]; field_simp
    linarith
  have hlo : γ / 2 < α₁ := by
    have : 0 < 1 / γ := by positivity
    linarith
  obtain ⟨hc0, hc1⟩ := bpz_gaussParameterC_half_mem hγ hlo hαhi
  have h2c : 2 * (1 - c) = κ := bpz_gaussParameterC_half γ α₁
  -- the functions near zero
  set φ : ℝ → ℝ := fun t => Complex.normSq (H a b c t) with hφ
  set ψ : ℝ → ℝ := fun t => Complex.normSq (H (a - c + 1) (b - c + 1)
    (2 - c) t) with hψ
  have hcφ : ∀ n : ℕ, (c : ℂ) ≠ -n := bpz_ne_neg_nat_of_pos hc0
  have hcψ : ∀ n : ℕ, (2 - (c : ℂ)) ≠ -n := by
    have h := bpz_ne_neg_nat_of_pos (c := 2 - c) (by linarith)
    intro n; push_cast at h; exact h n
  have hφd : ContDiffOn ℝ 2 φ (Set.Ioo (-1) 1) := bpzHG_contDiffOn_normSq hH hcφ
  have hψd : ContDiffOn ℝ 2 ψ (Set.Ioo (-1) 1) := bpzHG_contDiffOn_normSq hH hcψ
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hψ0 : ψ 0 = 1 := by
    simp [hψ, Complex.ofReal_zero, bpzHG_eq_one_at_zero hH hcψ, map_one]
  have hφdiff : DifferentiableAt ℝ φ 0 :=
    (hφd.differentiableOn (by norm_num)).differentiableAt hmem
  have hψcont : ContinuousAt ψ 0 := hψd.continuousOn.continuousAt hmem
  -- the restricted fusion expansion
  obtain ⟨r, hr, hrlim⟩ := gammaHalf_KRV_restricted_fusion
  -- the identity along `(0, 1)`
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      ρ * Cm * ψ t = B + r t / t ^ κ - Cm * ((φ t - φ 0) / t ^ κ) := by
    intro t ht0 ht1
    have hz : (t : ℂ) ∈ gaussCutPlane := by
      show (t : ℂ).im ≠ 0 ∨ (0 < (t : ℂ).re ∧ (t : ℂ).re < 1)
      right
      exact ⟨ht0, ht1⟩
    have h1 := hdiag _ hz
    have h2 := hr t
    rw [neg_div] at h2
    rw [h1] at h2
    rw [bpzHG_norm_sq_eq_normSq, bpzHG_norm_sq_eq_normSq, bpzHG_normSq_gaussFMinus,
      bpzHG_normSq_gaussFPlus H a b c ht0, h2c, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      at h2
    have htk : 0 < t ^ κ := Real.rpow_pos_of_pos ht0 κ
    simp [hφ, Complex.ofReal_zero, bpzHG_eq_one_at_zero hH hcφ, map_one]
    field_simp
    have e : Cm * (φ t + ρ * (t ^ κ * ψ t)) = Cm + B * t ^ κ + r t := h2
    linear_combination e
  -- limits along `t ↓ 0`
  have hlimL : Tendsto (ρ * Cm * ψ ·) (𝓝[>] 0) (𝓝 (ρ * Cm)) := by
    have : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
      exact hψ0.symm ▸ hψcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using this.const_mul (ρ * Cm)
  have hr0 : Tendsto (fun t : ℝ => r t / t ^ κ) (𝓝[>] 0) (𝓝 0) := by
    have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (nhdsWithin 0 {z : ℂ | z ≠ 0}) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact Complex.ofReal_ne_zero.mpr ht.ne'
    refine (hrlim.comp hof).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp, Complex.norm_real, Real.norm_of_nonneg ht.le, hκ]
  have hlimR : Tendsto (fun t : ℝ => B + r t / t ^ κ - Cm * ((φ t - φ 0) / t ^ κ)) (𝓝[>] 0)
      (𝓝 (B + 0 - Cm * 0)) :=
    (tendsto_const_nhds.add hr0).sub ((bpz_tendsto_sub_div_rpow hκ1 hφdiff).const_mul Cm)
  rw [add_zero, mul_zero, sub_zero] at hlimR
  exact tendsto_nhds_unique (hlimL.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with t ht
    exact key t ht.1 ht.2)) hlimR

end DOZZ.Proofs
