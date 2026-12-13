/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.BarrierCauchyLocalEstimates

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

theorem compatible_finite_coarse_double_root_barrier_probability_tendsto_uniformly
    {Ω α : Type*} {n : ℕ} [MeasurableSpace Ω] [Nonempty (Fin n)]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (S : Set α) (rootX rootY : α → ℂ)
    (hrootX : ∀ a ∈ S, rootX a ∈ K) (hrootY : ∀ a ∈ S, rootY a ∈ K)
    (scale : Fin n → ℕ) (center : α → Fin n → ℂ)
    (hcenter : ∀ a ∈ S, ∀ i, center a i ∈ K)
    (hscale : ∀ i, Real.exp (-(scale i : ℝ)) ≤ min ε₀ ε₁)
    (hv : ∀ a ∈ S, ∀ i, 1 ≤ gaussianVariance P
      (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i)))
    (b₁ b₂ : Bool) (barrier : Fin n → ℝ) (Γ : Set ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hΓ : ∀ γ ∈ Γ, |γ| ≤ B) :
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ,
        0 < ε → ε ≤ min δ (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ a ∈ S,
          |(∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-(scale i : ℝ))) (center a i)) barrier
                (fun i => γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                    (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
                  γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                    (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a))) ω ∂P) -
            (∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-(scale i : ℝ))) (center a i)) barrier
                (fun i => γ * coarseKernel (scale i) (rootX a) (center a i) +
                  γ * coarseKernel (scale i) (rootY a) (center a i)) ω ∂P)| < η := by
  obtain ⟨_, _, _, _, hFixedCoarse⟩ := hYZ
  obtain ⟨coarseKernel, hfixedY⟩ := hY.fixedCoarseLimit
  have hcovComm (f g : Ω → ℝ) : gaussianCovariance P f g = gaussianCovariance P g f :=
    integral_congr_ae (ae_of_all P fun ω => by ring)
  let W : α → Ω → Fin n → ℝ := fun a ω i => Y ω (Real.exp (-(scale i : ℝ))) (center a i)
  have hW : ∀ a ∈ S, IsCenteredJointlyGaussian P (W a) := fun a _ =>
    hY.gaussian n (fun i => (Real.exp (-(scale i : ℝ)), center a i))
      fun i => ⟨Real.exp_pos _, (hscale i).trans (min_le_left _ _)⟩
  let c : ℝ → ℝ → ℝ → α → Fin n → ℝ := fun ε ε' γ a i =>
    γ * gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
      γ * gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a))
  let d : ℝ → α → Fin n → ℝ := fun γ a i =>
    γ * coarseKernel (scale i) (rootX a) (center a i) + γ * coarseKernel (scale i) (rootY a) (center a i)
  have hcoord : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i, |c ε ε' γ a i - d γ a i| < η := by
    intro η hη
    let η' : ℝ := η / (8 * (B + 1))
    have hη' : 0 < η' := by dsimp [η']; positivity
    have hrootCov (i : Fin n) (root : α → ℂ) (hroot : ∀ a ∈ S, root a ∈ K) :
        ∃ δi : ℝ, 0 < δi ∧ ∀ ε : ℝ, 0 < ε → ε ≤ min δi (min ε₀ ε₁) → ∀ b : Bool, ∀ a ∈ S,
          |gaussianCovariance P (fun ω => W a ω i) (fun ω => if b then Y ω ε (root a) else Z ω ε (root a)) -
            coarseKernel (scale i) (root a) (center a i)| < 2 * η' := by
      obtain ⟨δY, hδY, hYlim⟩ := hfixedY K hK hKU (scale i) ((hscale i).trans (min_le_left _ _)) η' hη'
      obtain ⟨δZ, hδZ, hZlim⟩ := hFixedCoarse K hK hKU (scale i) (hscale i) η' hη'
      refine ⟨min δY δZ, lt_min hδY hδZ, fun ε hε hεcut b a ha => ?_⟩
      have hY' : |gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
          (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (center a i)| < η' := by
        simpa only [hcovComm] using hYlim ε hε (le_min ((hεcut.trans (min_le_left _ _)).trans (min_le_left _ _))
          ((hεcut.trans (min_le_right _ _)).trans (min_le_left _ _))) (root a) (hroot a ha) (center a i) (hcenter a ha i)
      cases b
      · simp only [W, Bool.false_eq_true, ↓reduceIte]
        have hZ' : |gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
            (fun ω => Z ω ε (root a)) - gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
            (fun ω => Y ω ε (root a))| < η' := by
          simpa only [hcovComm] using hZlim ε hε (le_min ((hεcut.trans (min_le_left _ _)).trans (min_le_right _ _))
            (hεcut.trans (min_le_right _ _))) (root a) (hroot a ha) (center a i) (hcenter a ha i)
        exact (abs_sub_le _ (gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
          (fun ω => Y ω ε (root a))) _).trans_lt (by linarith)
      · simp only [W, ↓reduceIte]
        exact hY'.trans (by linarith)
    have hlocal (i : Fin n) : ∃ δi : ℝ, 0 < δi ∧ ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δi (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δi (min ε₀ ε₁) → ∀ γ ∈ Γ, ∀ a ∈ S, |c ε ε' γ a i - d γ a i| < η := by
      obtain ⟨δ₁, hδ₁, h1⟩ := hrootCov i rootX hrootX
      obtain ⟨δ₂, hδ₂, h2⟩ := hrootCov i rootY hrootY
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε ε' hε hεc hε' hε'c γ hγ a ha => ?_⟩
      have hc₁ := h1 ε hε (le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _)) (hεc.trans (min_le_right _ _))) b₁ a ha
      have hc₂ := h2 ε' hε' (le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_right _ _)) (hε'c.trans (min_le_right _ _))) b₂ a ha
      have hγB := hΓ γ hγ
      have hηeq : η' * (8 * (B + 1)) = η := by dsimp [η']; field_simp
      calc |c ε ε' γ a i - d γ a i|
          = |γ * (gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) -
              coarseKernel (scale i) (rootX a) (center a i)) +
            γ * (gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
              coarseKernel (scale i) (rootY a) (center a i))| := by dsimp [c, d]; congr 1; ring
        _ ≤ |γ| * |gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) -
              coarseKernel (scale i) (rootX a) (center a i)| +
            |γ| * |gaussianCovariance P (fun ω => W a ω i) (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
              coarseKernel (scale i) (rootY a) (center a i)| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ B * (2 * η') + B * (2 * η') := add_le_add
            ((mul_le_mul_of_nonneg_left hc₁.le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hγB (by positivity)))
            ((mul_le_mul_of_nonneg_left hc₂.le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hγB (by positivity)))
        _ < η := by rw [← hηeq]; nlinarith [mul_pos hη' (show 0 < B + 2 by linarith)]
    choose δi hδi hshift using hlocal
    obtain ⟨i₀, hmin⟩ := Finite.exists_min δi
    refine ⟨min (δi i₀) (min ε₀ ε₁), lt_min (hδi i₀) (lt_min hY.cutoffPositive hZ.cutoffPositive),
      fun ε ε' hε hεc hε' hε'c γ hγ a ha i => hshift i ε ε' hε
        (le_min ((hεc.trans (min_le_left _ _)).trans (hmin i)) (hεc.trans (min_le_right _ _))) hε'
        (le_min ((hε'c.trans (min_le_left _ _)).trans (hmin i)) (hε'c.trans (min_le_right _ _))) γ hγ a ha⟩
  have hprob := finite_gaussian_rectangle_probability_two_shift_tendsto_uniformly P Γ S W hW barrier hv c d hcoord
  refine ⟨coarseKernel, fun η hη => ?_⟩
  obtain ⟨δ₀, hδ₀, hprob'⟩ := hprob η hη
  refine ⟨min δ₀ (min ε₀ ε₁), lt_min hδ₀ (lt_min hY.cutoffPositive hZ.cutoffPositive),
    fun ε ε' hε hεc hε' hε'c γ hγ a ha => hprob' ε ε' hε
      ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _)) hε'
      ((hε'c.trans (min_le_left _ _)).trans (min_le_left _ _)) γ hγ a ha⟩

theorem compatible_mixed_off_diagonal_wick_factor_tendsto_uniformly
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (_hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (s : ℝ) (hs : 0 < s)
    (S : Set (ℂ × ℂ)) (hS : IsCompact S)
    (hSxy : ∀ p ∈ S, p.1 ∈ K ∧ p.2 ∈ K ∧ s ≤ ‖p.1 - p.2‖)
    (b₁ b₂ : Bool) (Γ : Set ℝ) (B : ℝ)
    (hΓ : ∀ γ ∈ Γ, |γ| ≤ B) :
    ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δ (min ε₀ ε₁) →
          0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
          ∀ γ ∈ Γ, ∀ p ∈ S,
            |Real.exp (γ ^ 2 * gaussianCovariance P
                (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
                (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) -
              Real.exp (γ ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2))| < η := by
  obtain ⟨_, _, _, hOffDiagonal, _⟩ := hYZ
  obtain ⟨H, hH, hYoff⟩ := hY.offDiagonalLimit
  have hcovComm (f g : Ω → ℝ) : gaussianCovariance P f g = gaussianCovariance P g f :=
    integral_congr_ae (ae_of_all P fun ω => by ring)
  refine ⟨H, hH, fun η hη => ?_⟩
  let lim : ℂ × ℂ → ℝ := fun p => Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2
  have hsep (p : ℂ × ℂ) (hp : p ∈ S) : 0 < ‖p.1 - p.2‖ := lt_of_lt_of_le hs (hSxy p hp).2.2
  have hinv : ContinuousOn (fun p : ℂ × ℂ => ‖p.1 - p.2‖⁻¹) S :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖).continuousOn.inv₀ fun p hp => (hsep p hp).ne'
  have hlog : ContinuousOn (fun p : ℂ × ℂ => Real.log (1 / ‖p.1 - p.2‖)) S :=
    ContinuousOn.comp' Real.continuousOn_log (by simpa [one_div] using hinv)
      fun p hp => (one_div_pos.mpr (hsep p hp)).ne'
  have hlim : ContinuousOn lim S := hlog.add (hH.mono fun p hp => ⟨hKU (hSxy p hp).1, hKU (hSxy p hp).2.1⟩)
  obtain ⟨R₀, hR₀⟩ := hS.bddAbove_image hlim.abs
  let R : ℝ := max 0 R₀
  have hlimB (p : ℂ × ℂ) (hp : p ∈ S) : |lim p| ≤ R := (hR₀ ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let E : ℝ × ℝ → ℝ := fun z => Real.exp (z.1 ^ 2 * z.2)
  have hUC : UniformContinuousOn E (Set.Icc (-B) B ×ˢ Set.Icc (-(R + 1)) (R + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (by fun_prop : Continuous E).continuousOn
  obtain ⟨δE, hδE, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  let ηcov : ℝ := min δE 1
  have hη' : 0 < ηcov / 3 := by dsimp [ηcov]; positivity
  obtain ⟨δY, hδY, hYclose⟩ := hYoff K hK hKU s hs (ηcov / 3) hη'
  obtain ⟨δC, hδC, hCclose⟩ := hOffDiagonal K hK hKU s hs (ηcov / 3) hη'
  refine ⟨min δY δC, lt_min hδY hδC, fun ε ε' hε hεc hε' hε'c γ hγ p hp => ?_⟩
  have hpK := hSxy p hp
  have hεY : ε ≤ min δY ε₀ := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_left _ _))
    ((hεc.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε'Y : ε' ≤ min δY ε₀ := le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_left _ _))
    ((hε'c.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεC : ε ≤ min δC (min ε₀ ε₁) := le_min ((hεc.trans (min_le_left _ _)).trans (min_le_right _ _))
    (hεc.trans (min_le_right _ _))
  have hε'C : ε' ≤ min δC (min ε₀ ε₁) := le_min ((hε'c.trans (min_le_left _ _)).trans (min_le_right _ _))
    (hε'c.trans (min_le_right _ _))
  have hbase := hYclose ε ε' hε hεY hε' hε'Y p.1 hpK.1 p.2 hpK.2.1 hpK.2.2
  set cv := gaussianCovariance P (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
    (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)
  have hcovErr : |cv - lim p| < ηcov := by
    have hc : |cv - gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω ε' p.2)| < ηcov / 3 := by
      cases b₁ <;> cases b₂
      · exact (hCclose ε ε' hε hεC hε' hε'C p.1 hpK.1 p.2 hpK.2.1 hpK.2.2).2
      · simpa only [cv, hcovComm, Bool.false_eq_true, ↓reduceIte] using
          (hCclose ε' ε hε' hε'C hε hεC p.2 hpK.2.1 p.1 hpK.1 (by rw [norm_sub_rev]; exact hpK.2.2)).1
      · exact (hCclose ε ε' hε hεC hε' hε'C p.1 hpK.1 p.2 hpK.2.1 hpK.2.2).1
      · simp [cv, hη']
    exact (abs_sub_le cv _ (lim p)).trans_lt (by linarith)
  have hcovD : cv ∈ Set.Icc (-(R + 1)) (R + 1) := abs_le.mp <|
    ((show |cv| = |(cv - lim p) + lim p| by congr 1; ring).le.trans (abs_add_le _ _)).trans
      (by linarith [hlimB p hp, hcovErr.le, min_le_right δE 1])
  have hpairDist : dist (γ, lim p) (γ, cv) < δE := by
    have h2 : dist (lim p) cv < δE := by simpa [Real.dist_eq, abs_sub_comm] using lt_of_lt_of_le hcovErr (min_le_left _ _)
    simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h2
  simpa [E, lim, cv, Real.dist_eq, abs_sub_comm] using
    hmod (γ, lim p) ⟨abs_le.mp (hΓ γ hγ), abs_le.mp ((hlimB p hp).trans (by linarith))⟩
      (γ, cv) ⟨abs_le.mp (hΓ γ hγ), hcovD⟩ hpairDist

end DOZZ.Proofs
