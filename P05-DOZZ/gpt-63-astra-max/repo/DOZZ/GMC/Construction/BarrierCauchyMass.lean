/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Construction.GMCExpCovarianceWeight
public import DOZZ.GMC.FiniteChaosNegativePower
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Mixed-cutoff barrier estimates for compatible admissible logarithmic regularizations. -/

/-- A mixed pair of fine Wick roots from two compatible admissible regularizations is controlled
by the first regularization's coarse barrier. The cutoff scales and roots may vary independently.
This is the pointwise mixed-kernel estimate used before integrating over the spatial variables. -/
theorem compatible_two_root_wick_pair_good_barrier_power_bound_BarrierCauchyLocalEstimates
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (b₁ b₂ : Bool)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), Real.exp (-k) ≤ min ε₀ ε₁ →
      ∀ ε δ : ℝ, 0 < ε → ε ≤ min ε₀ ε₁ → ε ≤ Real.exp (-k) →
        0 < δ → δ ≤ min ε₀ ε₁ → δ ≤ Real.exp (-k) → ∀ κ : ℝ,
    ∀ x y : ℂ, x ∈ K → y ∈ K →
      ‖x - y‖ ≤ Real.exp (-k) → 0 < ‖x - y‖ →
      ∀ ρ : ℝ, ρ = max ‖x - y‖ (max ε δ) →
      Real.log (1 / ρ) - 1 < k →
      ∀ η g a : ℝ, 0 < η → η < 1 → 0 < g → a < 2 * g →
      C < k → C ≤ η * k →
      2 * g * C + 1 ≤ η * (2 * g - a) * k →
      0 ≤ κ →
      g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g * (if b₁ then Y else Z) ω ε x - g ^ 2 / 2 * gaussianVariance P
            (fun ω => (if b₁ then Y else Z) ω ε x))) *
        ENNReal.ofReal (Real.exp
          (g * (if b₂ then Y else Z) ω δ y - g ^ 2 / 2 * gaussianVariance P
            (fun ω => (if b₂ then Y else Z) ω δ y))) *
        Set.indicator {ω | Y ω (Real.exp (-k)) x ≤ a * k}
          (fun _ => (1 : ℝ≥0∞)) ω ∂P ≤
        ENNReal.ofReal (Real.exp (g ^ 2 * C +
          ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) * ‖x - y‖ ^ (-κ)) := by
  rcases hYZ with ⟨hJoint, hCov, hCoarse, hOffDiagonal, hFixedCoarse⟩
  obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
  obtain ⟨CmY, hCmY, hmixY⟩ := hY.coarseMixedBound K hK hKU
  obtain ⟨CmZ, hCmZ, hmixZ⟩ := hCoarse K hK hKU
  obtain ⟨Cyy, hCyy, hcovYY⟩ := hY.covarianceBound K hK hKU
  obtain ⟨Czz, hCzz, hcovZZ⟩ := hZ.covarianceBound K hK hKU
  obtain ⟨Cyz, hCyz, hcovYZ⟩ := hCov K hK hKU
  let C₀ := Cv + CmY + CmZ + Cyy + Czz + Cyz
  have hC₀nonneg : 0 ≤ C₀ := by
    positivity
  have hCvC : Cv ≤ C₀ := by linarith [hCmY, hCmZ, hCyy, hCzz, hCyz]
  have hCyyC : Cyy ≤ C₀ := by linarith [hCv, hCmY, hCmZ, hCzz, hCyz]
  have hCzzC : Czz ≤ C₀ := by linarith [hCv, hCmY, hCmZ, hCyy, hCyz]
  have hCyzC : Cyz ≤ C₀ := by linarith [hCv, hCmY, hCmZ, hCyy, hCzz]
  refine ⟨C₀, hC₀nonneg, ?_⟩
  intro k hkcut ε δ hε hεcut₀ hεcut hδ hδcut₁ hδcut κ
    x y hx hy hxy hxypos ρ hρdef hfloor
  let r := Real.exp (-k)
  let q : Fin 3 → Bool × ℝ × ℂ := fun i =>
    if i = 0 then (true, r, x) else if i = 1 then (b₁, ε, x) else (b₂, δ, y)
  let V : Ω → Fin 3 → ℝ := fun ω i =>
    if (q i).1 then Y ω (q i).2.1 (q i).2.2 else Z ω (q i).2.1 (q i).2.2
  have hcovV₁ : |gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω 1) - (k : ℝ)| ≤ C₀ := by
    cases b₁ with
    | false =>
        have h := hmixZ k (le_trans hkcut (min_le_left _ _)) ε hε (le_min
          (le_trans hεcut₀ (min_le_right _ _)) hεcut) x hx
        have h' := h
        exact h'.trans (by linarith [hCv, hCmY, hCyy, hCzz, hCyz])
    | true =>
        have h := hmixY k (le_trans hkcut (min_le_left _ _)) ε hε hεcut x hx
        have h' := h
        exact h'.trans (by linarith [hCv, hCmZ, hCyy, hCzz, hCyz])
  have hlog : Real.log (1 / max ‖x - y‖ (max r δ)) = k := by
    conv_lhs => arg 1; arg 2; equals r => rw [max_eq_left hδcut, max_eq_right hxy]
    simp [r]
  have hcovV₂ : |gaussianCovariance P (fun ω => V ω 0)
      (fun ω => V ω 2) - (k : ℝ)| ≤ C₀ := by
    cases b₂ with
    | false =>
        have h := hcovYZ r δ (Real.exp_pos _) (le_trans hkcut (min_le_left _ _))
          hδ (le_trans hδcut₁ (min_le_right _ _)) x hx y hy
        have h' : |gaussianCovariance P (fun ω => V ω 0)
            (fun ω => V ω 2) - (k : ℝ)| ≤ Cyz := by
          have hbound := h
          rw [hlog] at hbound
          exact hbound
        exact h'.trans hCyzC
    | true =>
        have h := hcovYY r δ (Real.exp_pos _) (le_trans hkcut (min_le_left _ _))
          hδ (le_trans hδcut₁ (min_le_left _ _)) x hx y hy
        have h' : |gaussianCovariance P (fun ω => V ω 0)
            (fun ω => V ω 2) - (k : ℝ)| ≤ Cyy := by
          have hbound := h
          rw [hlog] at hbound
          exact hbound
        exact h'.trans hCyyC
  have hcovComm (f g : Ω → ℝ) :
      gaussianCovariance P f g = gaussianCovariance P g f := by
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by ring)
  have hcovRoot : gaussianCovariance P (fun ω => V ω 1)
      (fun ω => V ω 2) ≤ Real.log (1 / ρ) + C₀ := by
    have h' : |gaussianCovariance P (fun ω => V ω 1)
        (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ C₀ := by
      cases b₁ with
      | true =>
        cases b₂ with
        | true =>
          have h := hcovYY ε δ hε (le_trans hεcut₀ (min_le_left _ _))
            hδ (le_trans hδcut₁ (min_le_left _ _)) x hx y hy
          have h' : |gaussianCovariance P (fun ω => V ω 1)
              (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ Cyy := by
            simpa [V, q, hρdef] using h
          exact h'.trans hCyyC
        | false =>
          have h := hcovYZ ε δ hε (le_trans hεcut₀ (min_le_left _ _))
            hδ (le_trans hδcut₁ (min_le_right _ _)) x hx y hy
          have h' : |gaussianCovariance P (fun ω => V ω 1)
              (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ Cyz := by
            simpa [V, q, hρdef] using h
          exact h'.trans hCyzC
      | false =>
        cases b₂ with
        | true =>
          have h := hcovYZ δ ε hδ (le_trans hδcut₁ (min_le_left _ _))
            hε (le_trans hεcut₀ (min_le_right _ _)) y hy x hx
          have h' : |gaussianCovariance P (fun ω => V ω 1)
              (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ Cyz := by
            simpa [V, q, hρdef, hcovComm, norm_sub_rev, max_comm] using h
          exact h'.trans hCyzC
        | false =>
          have h' : |gaussianCovariance P (fun ω => V ω 1)
              (fun ω => V ω 2) - Real.log (1 / ρ)| ≤ Czz := by
            simpa [V, q, hρdef] using hcovZZ ε δ hε (le_trans hεcut₀ (min_le_right _ _))
              hδ (le_trans hδcut₁ (min_le_right _ _)) x hx y hy
          exact h'.trans hCzzC
    have hupper := (abs_le.mp h').2
    linarith
  intro η g a hη hη1 hg hag hCk hCeta hgap hκ hκexp
  have hpair := finite_gaussian_wick_pair_good_barrier_power_bound P V (by
    apply hJoint 3 q
    intro i
    fin_cases i
    · grind
    · exact ⟨hε, hεcut₀⟩
    · exact ⟨hδ, hδcut₁⟩)
    1 2 0 (by decide) g a C₀ η (k : ℝ) ‖x - y‖ ρ κ hg hag (lt_of_le_of_lt hC₀nonneg hCk) hη hη1
    hCeta hgap (by
      have h := hvar k (le_trans hkcut (min_le_left _ _)) x hx
      exact h.trans hCvC) hcovV₁ hcovV₂ (hρdef ▸ lt_of_lt_of_le (lt_of_lt_of_le hε (le_max_left _ _)) (le_max_right _ _)) ((hρdef ▸ max_le hxy (max_le hεcut hδcut)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k)))) hxypos (hρdef ▸ le_max_left _ _) hcovRoot hfloor
    hκ hκexp
  cases b₁ <;> cases b₂ <;> simpa [V, q, r] using hpair

/-! Uniform finite-scale covariance and rectangle limits for mixed admissible cutoffs. -/

/-- For any choices of the two admissible regularization families, the finite coarse Gaussian
rectangle sees the same limiting two-root tilt shift. The first family supplies the coarse
barrier coordinates; compatibility transfers the fixed-coarse limit for every `Z` root to the
same kernel as for `Y`. -/
theorem compatible_finite_coarse_two_root_shift_tendsto_uniformly
    {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (_hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (S : Set α) (rootX rootY : α → ℂ)
    (hrootX : ∀ a ∈ S, rootX a ∈ K) (hrootY : ∀ a ∈ S, rootY a ∈ K)
    (scale : ι → ℕ) (center : α → ι → ℂ)
    (hcenter : ∀ a ∈ S, ∀ i, center a i ∈ K)
    (hscale : ∀ i, Real.exp (-scale i) ≤ min ε₀ ε₁)
    (b₁ b₂ : Bool) (Γ : Set ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hΓ : ∀ γ ∈ Γ, |γ| ≤ B) :
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ,
        0 < ε → ε ≤ min δ (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i,
          |γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
            γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
            (γ * coarseKernel (scale i) (rootX a) (center a i) +
              γ * coarseKernel (scale i) (rootY a) (center a i))| < η := by
  rcases hYZ with ⟨_hJoint, _hCov, _hCoarse, _hOffDiagonal, hFixedCoarse⟩
  obtain ⟨coarseKernel, hfixedY⟩ := hY.fixedCoarseLimit
  refine ⟨coarseKernel, ?_⟩
  intro η hη
  let η' := η / (8 * (B + 1))
  have hη' : 0 < η' := by positivity
  have hcovComm : ∀ (f g : Ω → ℝ),
      gaussianCovariance P f g = gaussianCovariance P g f := by
    intro f g
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by ring)
  have hrootCov (i : ι) (root coarse : α → ℂ)
      (hroot : ∀ a ∈ S, root a ∈ K) (hcoarse : ∀ a ∈ S, coarse a ∈ K) :
      ∃ δi : ℝ, 0 < δi ∧ ∀ ε : ℝ, 0 < ε →
        ε ≤ min δi (min ε₀ ε₁) → ∀ b : Bool, ∀ a ∈ S,
        |gaussianCovariance P
            (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
            (fun ω => if b then Y ω ε (root a) else Z ω ε (root a)) -
          coarseKernel (scale i) (root a) (coarse a)| < 2 * η' := by
    obtain ⟨δY, hδY, hYlimit⟩ := hfixedY K hK hKU _
      (le_trans (hscale i) (min_le_left _ _)) η' hη'
    obtain ⟨δZ, hδZ, hZlimit⟩ := hFixedCoarse K hK hKU _
      (hscale i) η' hη'
    let δi := min δY δZ
    have hδi := lt_min hδY hδZ
    refine ⟨δi, hδi, ?_⟩
    intro ε hε hεcut b a ha
    have hYlim := hYlimit ε hε (by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
      · exact le_trans (hεcut.trans (min_le_right _ _)) (min_le_left _ _)) _ (hroot a ha) _ (hcoarse a ha)
    have hYlim' : |gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
          (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a)| < η' := by
      simpa [hcovComm] using hYlim
    cases b
    · have hZlim := hZlimit ε hε (by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_right _ _)
      · exact hεcut.trans (min_le_right _ _)) _ (hroot a ha) _ (hcoarse a ha)
      have hZlim' : |gaussianCovariance P
            (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
            (fun ω => Z ω ε (root a)) - gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
              (fun ω => Y ω ε (root a))| < η' := by
        simpa [hcovComm] using hZlim
      calc
        |gaussianCovariance P (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
              (fun ω => Z ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a)|
            = |(gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                  (fun ω => Z ω ε (root a)) - gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                    (fun ω => Y ω ε (root a))) +
                (gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                  (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a))| := by
                    ring
        _ ≤ |gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                (fun ω => Z ω ε (root a)) - gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                  (fun ω => Y ω ε (root a))| +
              |gaussianCovariance P
                  (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (coarse a))
                  (fun ω => Y ω ε (root a)) - coarseKernel (scale i) (root a) (coarse a)| :=
                    abs_add_le _ _
      linarith
    · grind
  have hlocal (i : ι) : ∃ δi : ℝ, 0 < δi ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δi (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δi (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ a ∈ S,
          |γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
            γ * gaussianCovariance P
                (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
                (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a)) -
            (γ * coarseKernel (scale i) (rootX a) (center a i) +
              γ * coarseKernel (scale i) (rootY a) (center a i))| < η := by
    obtain ⟨δ₁, hδ₁, hfirst⟩ := hrootCov i rootX _
      hrootX (fun a ha => hcenter a ha i)
    obtain ⟨δ₂, hδ₂, hsecond⟩ := hrootCov i rootY _
      hrootY (fun a ha => hcenter a ha i)
    let δi := min δ₁ δ₂
    have hδi := lt_min hδ₁ hδ₂
    refine ⟨δi, hδi, ?_⟩
    intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
    have hcov₁ := hfirst ε hε (by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
      · exact hεcut.trans (min_le_right _ _)) b₁ a ha
    have hcov₂ := hsecond ε' hε' (by
      apply le_min
      · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_right _ _)
      · exact hε'cut.trans (min_le_right _ _)) b₂ a ha
    have hγbound := hΓ γ hγ
    let c₁ : ℝ := gaussianCovariance P
      (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
      (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a))
    let c₂ : ℝ := gaussianCovariance P
      (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center a i))
      (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a))
    let k₁ : ℝ := coarseKernel (scale i) (rootX a) (center a i)
    let k₂ : ℝ := coarseKernel (scale i) (rootY a) (center a i)
    have hc₁ : |c₁ - k₁| < 2 * η' := by assumption
    have hc₂ : |c₂ - k₂| < 2 * η' := by assumption
    have hsumBound :
        |γ * (c₁ - k₁)| + |γ * (c₂ - k₂)| ≤
          4 * B * η' := by
      simp
      trans |γ| * (2 * η') + |γ| * (2 * η')
      · gcongr
      refine le_of_le_of_eq (b := B * (2 * η') + B * (2 * η')) ?_ ?_
      · gcongr
      ring
    have hsmall : 4 * B * η' < η := by
      rw [← show η' * (8 * (B + 1)) = η by
        dsimp [η']
        field_simp]
      nlinarith [mul_pos hη' (show 0 < B + 2 by linarith)]
    calc
      |γ * c₁ + γ * c₂ - (γ * k₁ + γ * k₂)|
          = |γ * (c₁ - k₁) + γ * (c₂ - k₂)| := by ring
      _ ≤ |γ * (c₁ - k₁)| + |γ * (c₂ - k₂)| := abs_add_le _ _
      _ ≤ 4 * B * η' := hsumBound
    exact hsmall

  choose δi hδi hshift using hlocal
  obtain ⟨i₀, hmin⟩ := Finite.exists_min δi
  let δ := δi i₀
  refine ⟨δ, hδi i₀, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ a ha i
  have hδle := hmin i
  have h := hshift i ε ε' hε (by
    apply le_min
    · exact (hεcut.trans (min_le_left _ _)).trans hδle
    · exact hεcut.trans (min_le_right _ _)) hε' (by
    apply le_min
    · exact (hε'cut.trans (min_le_left _ _)).trans hδle
    · exact hε'cut.trans (min_le_right _ _)) γ hγ a ha
  exact h

/-- The finite-barrier rectangle probabilities for any mixed pair of regularization families
converge uniformly to one common coarse limit. This is the off-diagonal finite-scale convergence
input to the growing-barrier mixed-cutoff Cauchy argument. -/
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
    (hscale : ∀ i, Real.exp (-scale i) ≤ min ε₀ ε₁)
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
                (fun ω i => Y ω (Real.exp (-scale i)) (center a i)) barrier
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
  let q : α → Fin n → ℝ × ℂ := fun a i =>
    (Real.exp (-scale i), center a i)
  let W : α → Ω → Fin n → ℝ := fun a ω i => Y ω (q a i).1 (q a i).2
  have hshift := compatible_finite_coarse_two_root_shift_tendsto_uniformly
    P U dens ε₀ ε₁ Y Z hY hZ hYZ K hK hKU S rootX rootY hrootX hrootY
    scale center hcenter hscale b₁ b₂ Γ B hB hΓ
  obtain ⟨coarseKernel, hshift⟩ := hshift
  let c : ℝ → ℝ → ℝ → α → Fin n → ℝ := fun ε ε' γ a i =>
    γ * gaussianCovariance P (fun ω => W a ω i)
        (fun ω => if b₁ then Y ω ε (rootX a) else Z ω ε (rootX a)) +
      γ * gaussianCovariance P (fun ω => W a ω i)
        (fun ω => if b₂ then Y ω ε' (rootY a) else Z ω ε' (rootY a))
  let d : ℝ → α → Fin n → ℝ := fun γ a i =>
    γ * coarseKernel (scale i) (rootX a) (center a i) +
      γ * coarseKernel (scale i) (rootY a) (center a i)
  have hcoord : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε ε' : ℝ, 0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ →
        ∀ γ ∈ Γ, ∀ a ∈ S, ∀ i, |c ε ε' γ a i - d γ a i| < η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, hshift'⟩ := hshift η hη
    let δ := min δ₀ (min ε₀ ε₁)
    refine ⟨δ, lt_min hδ₀ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
    intro ε ε' hε hεcut hε' hε'cut γ hγ a ha i
    have h := hshift' ε ε' hε (by
      apply le_min
      · exact hεcut.trans (min_le_left _ _)
      · exact hεcut.trans (min_le_right _ _)) hε' (by
      apply le_min
      · exact hε'cut.trans (min_le_left _ _)
      · exact hε'cut.trans (min_le_right _ _)) γ hγ a ha i
    simpa [c, d, W, q] using h
  refine ⟨coarseKernel, ?_⟩
  intro η hη
  obtain ⟨δ₀, hδ₀, hprob'⟩ := finite_gaussian_rectangle_probability_two_shift_tendsto_uniformly
    P Γ S W (by
      intro a ha
      apply hY.gaussian n _
      intro i
      exact ⟨Real.exp_pos _, le_trans (hscale i) (min_le_left _ _)⟩) barrier hv c d hcoord η hη
  let δ := min δ₀ (min ε₀ ε₁)
  refine ⟨δ, lt_min hδ₀ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ a ha
  have h := hprob' ε ε' hε (by
    have hε' := hεcut.trans (min_le_left δ _)
    exact hε'.trans (min_le_left δ₀ _)) hε' (by
    exact (hε'cut.trans (min_le_left δ _)).trans (min_le_left δ₀ _)) γ hγ a ha
  assumption

/-- On a compact separated chart, every mixed Y/Z off-diagonal covariance has the same limit as
the Y/Y covariance. The two compatibility convergence clauses cover YZ and ZZ directly; the ZY
case follows by covariance symmetry. -/
theorem compatible_mixed_off_diagonal_covariance_tendsto_uniformly
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (_hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (s : ℝ) (hs : 0 < s)
    (b₁ b₂ : Bool) :
    ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ ε ε' : ℝ, 0 < ε → ε ≤ min δ (min ε₀ ε₁) →
          0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
          ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ →
            |gaussianCovariance P
                (fun ω => if b₁ then Y ω ε x else Z ω ε x)
                (fun ω => if b₂ then Y ω ε' y else Z ω ε' y) -
              (Real.log (1 / ‖x - y‖) + H x y)| < η := by
  rcases hYZ with ⟨_hJoint, _hCov, _hCoarse, hOffDiagonal, _hFixedCoarse⟩
  obtain ⟨H, hH, hYoff⟩ := hY.offDiagonalLimit
  refine ⟨H, hH, ?_⟩
  intro η hη
  let η' := η / 3
  have hη' : 0 < η' := by positivity
  obtain ⟨δY, hδY, hYclose⟩ := hYoff K hK hKU s hs η' hη'
  obtain ⟨δC, hδC, hCclose⟩ := hOffDiagonal K hK hKU s hs η' hη'
  have hcovComm (f g : Ω → ℝ) :
      gaussianCovariance P f g = gaussianCovariance P g f := by
    apply integral_congr_ae
    exact ae_of_all P (fun ω => by ring)
  refine ⟨min δY δC, lt_min hδY hδC, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut x hx y hy hxy
  have hεC : ε ≤ min δC (min ε₀ ε₁) := by
    apply le_min
    · exact (hεcut.trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact hεcut.trans (min_le_right _ _)
  have hε'C : ε' ≤ min δC (min ε₀ ε₁) := by
    apply le_min
    · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_right _ _)
    · exact hε'cut.trans (min_le_right _ _)
  have hbase :=
    hYclose ε ε' hε (by
      apply le_min
      · exact (hεcut.trans (min_le_left _ _)).trans (min_le_left _ _)
      · exact le_trans (hεcut.trans (min_le_right _ _)) (min_le_left _ _)) hε' (by
      apply le_min
      · exact (hε'cut.trans (min_le_left _ _)).trans (min_le_left _ _)
      · exact le_trans (hε'cut.trans (min_le_right _ _)) (min_le_left _ _)) x hx y hy hxy
  have hcombine {A B L : ℝ} (hAB : |A - B| < η') (hBL : |B - L| < η') :
      |A - L| < η := by
    trans η' + η'
    · refine lt_of_le_of_lt ?_ (add_lt_add hAB hBL)
      refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    dsimp [η']; linarith
  cases b₁ <;> cases b₂
  · have hcomp := hCclose ε ε' hε hεC hε' hε'C x hx y hy hxy
    have hcomp' := hcomp.2
    exact hcombine hcomp' hbase
  · have hcomp := hCclose ε' ε hε' hε'C hε hεC y hy x hx
      (by simpa [norm_sub_rev] using hxy)
    refine hcombine ?_ hbase
    simpa [hcovComm] using hcomp.1
  · exact hcombine (hCclose ε ε' hε hεC hε' hε'C x hx y hy hxy).1 hbase
  · exact lt_trans hbase (by dsimp [η']; linarith)

/-- The mixed two-root Wick prefactor converges uniformly to the common GMC kernel on compact
separated spatial sets, for all four choices of Y/Z families and bounded charges. -/
theorem compatible_mixed_off_diagonal_wick_factor_tendsto_uniformly
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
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
  obtain ⟨H, hH, hcovlim⟩ := compatible_mixed_off_diagonal_covariance_tendsto_uniformly
    P U dens ε₀ ε₁ Y Z hY hZ hYZ K hK hKU s hs b₁ b₂
  refine ⟨H, hH, ?_⟩
  intro η hη
  let lim : ℂ × ℂ → ℝ := fun p => Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2
  have hsep (p : ℂ × ℂ) (hp : p ∈ S) : 0 < ‖p.1 - p.2‖ :=
    lt_of_lt_of_le hs (hSxy p hp).2.2
  have hdist : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖ := by fun_prop
  have hinv : ContinuousOn (fun p => ‖p.1 - p.2‖⁻¹) S :=
    hdist.continuousOn.inv₀ (fun p hp => ne_of_gt (hsep p hp))
  have harg : ContinuousOn (fun p => 1 / ‖p.1 - p.2‖) S := by
    simpa using hinv
  have hlog : ContinuousOn (fun p => Real.log (1 / ‖p.1 - p.2‖)) S :=
    ContinuousOn.comp' Real.continuousOn_log harg (by
      intro p hp
      exact ne_of_gt (one_div_pos.mpr (hsep p hp)))
  have hHsub : S ⊆ U ×ˢ U := by
    intro p hp
    exact Set.mem_prod.mpr ⟨hKU (hSxy p hp).1, hKU (hSxy p hp).2.1⟩
  have hH' : ContinuousOn (fun p => H p.1 p.2) S := hH.mono hHsub
  have hlim : ContinuousOn lim S := by fun_prop
  have habs : ContinuousOn (fun p => |lim p|) S := hlim.abs
  obtain ⟨R₀, hR₀⟩ := hS.bddAbove_image habs
  let R : ℝ := max 0 R₀
  have hR : 0 ≤ R := le_max_left _ _
  have hlimBound (p : ℂ × ℂ) (hp : p ∈ S) : |lim p| ≤ R := by
    have hmem : |lim p| ∈ (fun p => |lim p|) '' S := ⟨p, hp, rfl⟩
    exact (hR₀ hmem).trans (le_max_right _ _)
  let D : Set ℝ := Set.Icc (-B) B
  let T : Set ℝ := Set.Icc (-(R + 1)) (R + 1)
  have hD : IsCompact D := isCompact_Icc
  have hT : IsCompact T := isCompact_Icc
  let E : ℝ × ℝ → ℝ := fun z => Real.exp (z.1 ^ 2 * z.2)
  have hE : Continuous E := by fun_prop
  have hET : IsCompact (D ×ˢ T) := hD.prod hT
  have hUC : UniformContinuousOn E (D ×ˢ T) := hET.uniformContinuousOn_of_continuous hE.continuousOn
  obtain ⟨δE, hδE, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  let ηcov : ℝ := min δE 1
  have hηcov : 0 < ηcov := lt_min hδE one_pos
  have hηcovE : ηcov ≤ δE := min_le_left _ _
  have hηcovOne : ηcov ≤ 1 := min_le_right _ _
  obtain ⟨δ, hδ, hcov⟩ := hcovlim ηcov hηcov
  refine ⟨δ, hδ, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ p hp
  have hpK := hSxy p hp
  have hcovErr : |gaussianCovariance P
        (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
        (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) - lim p| < ηcov :=
    hcov ε ε' hε hεcut hε' hε'cut _ hpK.1 _ hpK.2.1 hpK.2.2
  have hgammaD : γ ∈ D := by
    exact abs_le.mp (hΓ γ hγ)
  have hlimD : lim p ∈ T := by
    have hb := abs_le.mp (hlimBound p hp)
    constructor <;> linarith [hR]
  have hcovD : gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) ∈ T := by
    apply abs_le.mp
    trans |gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2) - lim p| + |lim p|
    · refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    linarith [hlimBound p hp, hcovErr.le, hηcovOne]
  have hpairDist : dist (γ, lim p) (γ, gaussianCovariance P
      (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
      (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) < δE := by
    have hsecond : dist (lim p) (gaussianCovariance P
        (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
        (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) < δE := by
      have h' := lt_of_lt_of_le hcovErr hηcovE
      simpa [Real.dist_eq, abs_sub_comm] using h'
    simpa [Prod.dist_eq, dist_self, max_eq_right] using hsecond
  have hEclose := hmod _ (Set.mem_prod.mpr ⟨hgammaD, hlimD⟩)
    _
    (Set.mem_prod.mpr ⟨hgammaD, hcovD⟩) hpairDist
  simpa [E, lim, Real.dist_eq, abs_sub_comm] using hEclose

/-! Growing-barrier tail bounds, their spatial integration, and the L² algebra criterion. -/

/-- Countable version of the weighted union bound. It lets one sum all omitted integer
barriers even though the final cutoff only activates a finite initial segment. -/
theorem lintegral_mul_indicator_exists_le_tsum
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) (w : Ω → ℝ≥0∞) (bad : ι → Ω → Prop)
    (hbadMeas : ∀ i, AEMeasurable (fun ω => w ω *
      Set.indicator {ω | bad i ω} (fun _ => 1) ω) P) :
    ∫⁻ ω, w ω * Set.indicator {ω | ∃ i, bad i ω}
        (fun _ => 1) ω ∂P ≤
      ∑' i, ∫⁻ ω, w ω * Set.indicator {ω | bad i ω}
        (fun _ => 1) ω ∂P := by
  rw [← lintegral_tsum hbadMeas]
  apply lintegral_mono
  intro ω
  by_cases hbad : ∃ i, bad i ω
  · obtain ⟨i, hi⟩ := hbad
    have hterm : w ω * Set.indicator {ω | bad i ω}
        (fun _ => 1) ω = w ω := by simp [hi]
    have hexists : ∃ j, bad j ω := ⟨i, hi⟩
    calc
      w ω * Set.indicator {ω | ∃ i, bad i ω}
          (fun _ => 1) ω = w ω := by simp [hexists]
      _ = w ω * Set.indicator {ω | bad i ω}
          (fun _ => 1) ω := hterm.symm
      _ ≤ ∑' j, w ω * Set.indicator {ω | bad j ω}
          (fun _ => 1) ω :=
            ENNReal.le_tsum
              (f := fun j => w ω * Set.indicator {ω | bad j ω}
                (fun _ => 1) ω) i
  · simp [hbad]

/-- The mixed double-root barrier rate is summable over the coarse scales whenever the barrier
slope is strictly above the charge. -/
theorem summable_compatible_mixed_double_root_barrier_rate
    (g a : ℝ) (hga : g < a) :
    Summable (fun k : ℕ => Real.exp (-((a - g) ^ 2 * k / 16))) := by
  let c := (a - g) ^ 2 / 16
  have hfun : (fun k : ℕ => Real.exp (-c * k)) =
      fun k : ℕ => Real.exp (-((a - g) ^ 2 * k / 16)) := by
    funext k
    congr 1
    ring
  rw [← hfun]
  /- The exponential barrier tail appearing in the good/bad construction is summable in the
integer scale whenever its rate is positive. -/
  have hc : 0 < c := by positivity
  have hratio0 : 0 ≤ Real.exp (-c) := Real.exp_nonneg _
  have hfun : (fun k : ℕ => Real.exp (-c * k)) =
      (Real.exp (-c) ^ ·) := by
    funext k
    conv_lhs => rhs; equals k * (-c) => ring
    rw [Real.exp_nat_mul]
  refine hfun ▸ summable_geometric_of_lt_one hratio0 ?_
  simpa using Real.exp_lt_exp.mpr (by linarith)

/-- The integrated cost of all omitted integer barriers tends to zero as the finite truncation
level grows. -/
theorem tendsto_compatible_mixed_double_root_barrier_tail_sum
    (g a : ℝ) (hga : g < a) :
    Tendsto
      (fun N => ∑' k : ℕ,
        ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (k + N : ℕ) / 16))))
      atTop (𝓝 0) := by
  let c := (a - g) ^ 2 / 16
  have hsummable : Summable (fun k : ℕ => Real.exp (-c * k)) := by
    apply (summable_compatible_mixed_double_root_barrier_rate g a hga).congr
    intro k
    congr 1
    ring
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (Real.exp (-c * k))
  have hfun :
      (fun N => ∑' k : ℕ,
        ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * (k + N : ℕ) / 16)))) =
      fun N => ∑' k : ℕ, f (k + N) := by
    funext N
    apply tsum_congr
    intro k
    simp only [f]
    congr 1
    simp only [Nat.cast_add, c]
    ring_nf
  exact hfun ▸ (ENNReal.tendsto_sum_nat_add f hsummable.tsum_ofReal_ne_top)

/-! Growing-barrier good masses for arbitrary compatible admissible regularizations. -/

/-- The thick-point event through log scale `r`: every integer coarse field scale between `k₀`
and the current cutoff scale stays below the linear barrier. -/
def admissibleGrowingBarrierSet {Ω : Type*}
    (Y : Ω → ℝ → ℂ → ℝ) (a : ℝ) (k₀ : ℕ) (r : ℝ) : Set (Ω × ℂ) :=
  {q | ∀ k : ℕ, k₀ ≤ k → (k : ℝ) ≤ r →
    Y q.1 (Real.exp (-(k : ℝ))) q.2 ≤ a * (k : ℝ)}

/-- The growing-barrier event is jointly measurable in the sample and spatial point. -/
theorem admissibleGrowingBarrierSet_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (a : ℝ) (k₀ : ℕ) (r : ℝ) :
    MeasurableSet (admissibleGrowingBarrierSet Y a k₀ r) := by
  classical
  let B : ℕ → Set (Ω × ℂ) := fun k =>
    if hk : k₀ ≤ k ∧ k ≤ r then
      {q | Y q.1 (Real.exp (-k)) q.2 ≤ a * k}
    else Set.univ
  conv => rhs; equals ⋂ k, B k =>
    ext q
    simp only [admissibleGrowingBarrierSet, Set.mem_iInter]
    constructor
    · grind
    · grind
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k₀ ≤ k ∧ k ≤ r
  · have hset : MeasurableSet
        {q : Ω × ℂ | Y q.1 (Real.exp (-(k : ℝ))) q.2 ≤ a * (k : ℝ)} :=
      measurableSet_le (hY.measurableAtScale (Real.exp (-(k : ℝ)))) measurable_const
    measurability
  · simp [B, hk]

/-- Every admissible Gaussian regularization is defined over a probability measure. -/
theorem admissibleLogRegularization_isProbabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) :
    IsProbabilityMeasure P := by
  let q : Fin 1 → ℝ × ℂ := fun _ => (ε₀ / 2, 0)
  exact (hY.gaussian 1 q (by
    intro i
    simp only [q]
    constructor <;> linarith [hY.cutoffPositive])).1

/-- At each regularization scale, the variance is measurable in the spatial coordinate. -/
theorem admissibleLogRegularization_variance_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (ε : ℝ) :
    Measurable (fun x => gaussianVariance P (fun ω => Y ω ε x)) := by
  have hsquare := ((hY.measurableAtScale ε).comp measurable_swap).pow_const 2
  have heq : (fun x : ℂ => gaussianVariance P (fun ω => Y ω ε x)) =
      fun x => ∫ ω, Y ω ε x ^ 2 ∂P := by
    funext x
    simp [gaussianVariance, gaussianCovariance, pow_two]
  exact heq ▸ hsquare.stronglyMeasurable.integral_prod_right.measurable

/-! The two-point kernel of growing-barrier good masses. -/

/-- Wick-pair tilting with a finite family of coarse rectangle constraints left visible. The
coarse coordinates may be any selected coordinates of the jointly Gaussian family; this is the
finite-barrier identity used to compare mixed cutoffs. -/
theorem finite_gaussian_wick_pair_tilt_with_coarse_rectangle
    {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure Ω) (V : Ω → ι → ℝ)
    (hV : IsCenteredJointlyGaussian P V) (p q : ι) (γ : ℝ)
    (e : κ → ι) (barrier : κ → ℝ) :
    let F : (ι → ℝ) → ℝ≥0∞ := fun z =>
      Set.indicator {z | ∀ i, z (e i) ≤ barrier i}
        (fun _ => 1) z
    ∫⁻ ω,
      ENNReal.ofReal (Real.exp (γ * V ω p - γ ^ 2 / 2 *
        gaussianVariance P (fun ω => V ω p))) *
      ENNReal.ofReal (Real.exp (γ * V ω q - γ ^ 2 / 2 *
        gaussianVariance P (fun ω => V ω q))) *
      F (V ω) ∂P =
    ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
      (gaussianCovariance P (fun ω => V ω p) (fun ω => V ω q) +
        gaussianCovariance P (fun ω => V ω q) (fun ω => V ω p)))) *
      (∫⁻ ω, F (fun i => V ω i + γ *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω p) + γ *
          gaussianCovariance P (fun ω => V ω i) (fun ω => V ω q)) ∂P) := by
  classical
  let F : (ι → ℝ) → ℝ≥0∞ := fun z =>
    Set.indicator {z | ∀ i, z (e i) ≤ barrier i}
      (fun _ => 1) z
  exact finite_gaussian_wick_pair_tilt P V hV p q γ F (measurable_const.indicator (by
    conv => rhs; equals (⋂ i : κ, {z : ι → ℝ | z (e i) ≤ barrier i}) =>
      symm
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (measurable_pi_apply _) measurable_const))

/-- Every finite Gaussian rectangle indicator has expectation between zero and one. -/
theorem integral_gaussianRectangleIndicator_abs_le_one
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (barrier shift : ι → ℝ) :
    |∫ ω, gaussianRectangleIndicator Z barrier shift ω ∂P| ≤ 1 := by
  classical
  let R : Set (ι → ℝ) := {z | ∀ i, z i + shift i ≤ barrier i}
  have hR : MeasurableSet R := by
    have hEq : (⋂ i, {z : ι → ℝ | z i + shift i ≤ barrier i}) = R := by
      ext z
      simp [R]
    rw [← hEq]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  let F : (ι → ℝ) → ℝ := fun z => if z ∈ R then 1 else 0
  have hF : Measurable F := Measurable.ite hR measurable_const measurable_const
  have hEq : gaussianRectangleIndicator Z barrier shift = F ∘ Z := by
    funext ω
    simp [gaussianRectangleIndicator, F, R]
  have hbound : ∀ᵐ ω ∂P, ‖gaussianRectangleIndicator Z barrier shift ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    dsimp [gaussianRectangleIndicator]
    split_ifs <;> norm_num
  have hPfinite : IsFiniteMeasure P := by
    refine ⟨?_⟩
    exact hZ.1.measure_univ ▸ ENNReal.one_lt_top
  have hone : Integrable (fun _ => (1 : ℝ)) P := by
    fun_prop
  have hRectIntegrable :=
    hone.mono' (hEq ▸ (hF.comp_aemeasurable (by
      apply AEMeasurable.of_eval
      intro i
      exact hZ.2.1 i)).aestronglyMeasurable) hbound
  have hnormResult :=
    (norm_integral_le_integral_norm (μ := P)
      (gaussianRectangleIndicator Z barrier shift)).trans (by
      calc
        _ ≤ ∫ ω, (1 : ℝ) ∂P :=
          integral_mono_ae hRectIntegrable.norm hone hbound
        _ = 1 := by
          simp [integral_const, Measure.real_def, hZ.1.measure_univ])
  assumption

/-- Uniform convergence of the Wick prefactor and the finite-barrier probability implies uniform
convergence of their mixed two-point product. The probability factors are bounded by one; only
the limiting Wick prefactor needs a uniform bound. -/
theorem tendsto_uniformlyOn_product_of_tendsto_uniformlyOn
    {α : Type*} (S : Set α) (M : ℝ) (hM : 0 ≤ M)
    (F F₀ G G₀ : ℝ → ℝ → α → ℝ)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ε' : ℝ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |F ε ε' p - F₀ 0 0 p| < δ)
    (hGcloseFam : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ε' : ℝ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |G ε ε' p - G₀ 0 0 p| < δ)
    (hF₀ : ∀ p ∈ S, |F₀ 0 0 p| ≤ M)
    (hG₀ : ∀ p ∈ S, |G₀ 0 0 p| ≤ 1)
    :
    ∀ η' : ℝ, 0 < η' → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ε' : ℝ,
      0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ∀ p ∈ S,
        |F ε ε' p * G ε ε' p - F₀ 0 0 p * G₀ 0 0 p| < η' := by
  intro η' hη'
  let δ : ℝ := min 1 (η' / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hη' (by positivity))
  have hδone : δ ≤ 1 := min_le_left _ _
  obtain ⟨εF, hεF, hFclose⟩ := hF δ hδ
  obtain ⟨εG, hεG, hGclose⟩ := hGcloseFam δ hδ
  let ε₀ : ℝ := min εF εG
  refine ⟨ε₀, lt_min hεF hεG, ?_⟩
  intro ε ε' hε hεcut hε' hε'cut p hp
  have hFc :=
    hFclose ε ε' hε (le_trans hεcut (min_le_left _ _)) hε'
      (le_trans hε'cut (min_le_left _ _)) p hp
  have hGc :=
    hGclose ε ε' hε (le_trans hεcut (min_le_right _ _)) hε'
      (le_trans hε'cut (min_le_right _ _)) p hp
  have hFbound : |F ε ε' p| ≤ M + δ := by
    refine le_of_le_of_eq (b := δ + M) ?_ ?_
    · refine le_trans ?_ (add_le_add hFc.le (hF₀ p hp))
      refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring
    ring
  have hsmall : (M + δ) * δ + δ < η' := by
    have hMd : M * δ ≤ η' / 4 := by
      trans η' * (M / (4 * (M + 1)))
      · refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (min_le_right _ _) hM) ?_
        ring
      refine le_of_le_of_eq (b := η' * (1 / 4)) ?_ ?_
      · apply mul_le_mul_of_nonneg_left _ hη'.le
        apply (div_le_div_iff₀ (by positivity)
          (by norm_num)).2
        linarith
      ring
    have hδsmall' : δ ≤ η' / 4 := by
      bound
    have hδsq : δ ^ 2 ≤ δ := by nlinarith [hδone, sq_nonneg (δ - 1)]
    nlinarith [hMd, hδsmall', hδsq]
  refine lt_of_le_of_lt ?_ hsmall
  calc
    _ = |F ε ε' p * (G ε ε' p - G₀ 0 0 p) +
          (F ε ε' p - F₀ 0 0 p) * G₀ 0 0 p| := by
            ring
    _ ≤ |F ε ε' p| * |G ε ε' p - G₀ 0 0 p| +
          |F ε ε' p - F₀ 0 0 p| * |G₀ 0 0 p| := by
            refine le_of_le_of_eq (abs_add_le _ _) ?_
            simp
    _ ≤ (M + δ) * δ + δ := by
      apply add_le_add
      · gcongr
      · refine le_of_le_of_eq (mul_le_mul hFc.le (hG₀ p hp) (abs_nonneg _) (by positivity)) ?_
        ring

/-- One regularized Gaussian Wick weight, in nonnegative form for Tonelli arguments. -/
def admissibleLogWickWeight
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (γ ε : ℝ) (x : ℂ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (γ * Y ω ε x - γ ^ 2 / 2 * gaussianVariance P (fun ω' => Y ω' ε x)))

/-- Mixed two-root Wick kernel with the growing barrier imposed at each root. -/
def compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (Y Z : Ω → ℝ → ℂ → ℝ) (γ a : ℝ) (k₀ : ℕ)
    (r s : ℝ) (x y : ℂ) (b₁ b₂ : Bool) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω,
    admissibleLogWickWeight P (if b₁ then Y else Z) γ (Real.exp (-r)) x ω *
    admissibleLogWickWeight P (if b₂ then Y else Z) γ (Real.exp (-s)) y ω *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
      (fun _ => (1 : ℝ≥0∞)) (ω, x) *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
      (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂P

/-- The mixed Wick kernel with both growing barriers truncated at the fixed integer level `m`.
This is the finite-dimensional approximation used on separated spatial slices. -/
def compatibleAdmissibleSelectedFiniteBarrierPairKernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y Z : Ω → ℝ → ℂ → ℝ) (γ a : ℝ) (k₀ m : ℕ)
    (ε δ : ℝ) (x y : ℂ) (b₁ b₂ : Bool) : ℝ≥0∞ := by
  classical
  exact ∫⁻ ω,
    admissibleLogWickWeight P (if b₁ then Y else Z) γ ε x ω *
    admissibleLogWickWeight P (if b₂ then Y else Z) γ δ y ω *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
      (fun _ => (1 : ℝ≥0∞)) (ω, x) *
    Set.indicator (admissibleGrowingBarrierSet Y a k₀ (m : ℝ))
      (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂P

/-- Once both cutoffs include every scale through `m`, the full growing-barrier kernel is
dominated by its finite-barrier truncation. -/
theorem compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_le_finiteBarrier
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y Z : Ω → ℝ → ℂ → ℝ) (γ a : ℝ) (k₀ m : ℕ)
    (r s : ℝ) (x y : ℂ) (b₁ b₂ : Bool)
    (hmr : m ≤ r) (hms : m ≤ s) :
    compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Z γ a k₀ r s x y b₁ b₂ ≤
      compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Z γ a k₀ m
        (Real.exp (-r)) (Real.exp (-s)) x y b₁ b₂ := by
  classical
  have hsubset (t : ℝ) (hmt : m ≤ t) (ω : Ω) (z : ℂ) :
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ t)
          (fun _ => (1 : ℝ≥0∞)) (ω, z) ≤
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => 1) (ω, z) := by
    by_cases hgood : (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ t
    · have hsmall : (ω, z) ∈ admissibleGrowingBarrierSet Y a k₀ m := by
        intro k hk₀ hkm
        exact hgood k hk₀ (le_trans hkm hmt)
      simp [Set.indicator, hgood, hsmall]
    · simp [Set.indicator, hgood]
  apply lintegral_mono
  intro ω
  let w₁ := admissibleLogWickWeight P (if b₁ then Y else Z) γ (Real.exp (-r)) x ω
  let w₂ := admissibleLogWickWeight P (if b₂ then Y else Z) γ (Real.exp (-s)) y ω
  have hbarrierProduct :
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
          (fun _ => (1 : ℝ≥0∞)) (ω, x) *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
          (fun _ => 1) (ω, y) ≤
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => (1 : ℝ≥0∞)) (ω, x) *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ m)
          (fun _ => 1) (ω, y) := by
    bound
  bound

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped BoundedContinuousFunction _root_.ENNReal _root_.NNReal

/-! Tonelli identities connecting growing-barrier test masses to their spatial pair kernel. -/

/-- A selected Wick weight is jointly measurable in the sample and spatial point at every
admissible cutoff. -/
theorem compatibleAdmissibleSelectedWickWeight_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (b : Bool) (γ ε : ℝ) :
    Measurable (fun q : Ω × ℂ =>
      admissibleLogWickWeight P (if b then Y else Z) γ ε q.2 q.1) := by
  cases b with
  | false =>
      change Measurable (fun q : Ω × ℂ => ENNReal.ofReal (Real.exp
        (γ * Z q.1 ε q.2 - γ ^ 2 / 2 *
          gaussianVariance P (fun ω => Z ω ε q.2))))
      have hv0 := admissibleLogRegularization_variance_measurable
        P U dens ε₁ Z hZ ε
      have hvar : Measurable (fun q : Ω × ℂ => gaussianVariance P
          (fun ω => Z ω ε q.2)) := hv0.comp measurable_snd
      have hfield :=
        hZ.measurableAtScale ε
      fun_prop
  | true =>
      change Measurable (fun q : Ω × ℂ => ENNReal.ofReal (Real.exp
        (γ * Y q.1 ε q.2 - γ ^ 2 / 2 *
          gaussianVariance P (fun ω => Y ω ε q.2))))
      have hv0 := admissibleLogRegularization_variance_measurable
        P U dens ε₀ Y hY ε
      have hvar : Measurable (fun q : Ω × ℂ => gaussianVariance P
          (fun ω => Y ω ε q.2)) := hv0.comp measurable_snd
      have hfield :=
        hY.measurableAtScale ε
      fun_prop

/-- The mixed growing-barrier pair kernel is measurable in its two spatial roots. -/
theorem compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (γ a : ℝ) (k₀ : ℕ) (r s : ℝ) (b₁ b₂ : Bool) :
    Measurable (fun p : ℂ × ℂ =>
      compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel
        P Y Z γ a k₀ r s p.1 p.2 b₁ b₂) := by
  classical
  let F : Ω × (ℂ × ℂ) → ℝ≥0∞ := fun q =>
    admissibleLogWickWeight P (if b₁ then Y else Z) γ (Real.exp (-r)) q.2.1 q.1 *
      admissibleLogWickWeight P (if b₂ then Y else Z) γ (Real.exp (-s)) q.2.2 q.1 *
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
        (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.1) *
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
        (fun _ => (1 : ℝ≥0∞)) (q.1, q.2.2)
  have hwick₁ : Measurable (fun q : Ω × (ℂ × ℂ) =>
      admissibleLogWickWeight P (if b₁ then Y else Z) γ
        (Real.exp (-r)) q.2.1 q.1) := by
    have h := compatibleAdmissibleSelectedWickWeight_measurable
      P U dens ε₀ ε₁ Y Z hY hZ b₁ γ (Real.exp (-r))
    exact h.comp (f := fun q : Ω × (ℂ × ℂ) => (q.1, q.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hF : Measurable F := ((hwick₁.mul (by
    have h := compatibleAdmissibleSelectedWickWeight_measurable
      P U dens ε₀ ε₁ Y Z hY hZ b₂ γ (Real.exp (-s))
    exact h.comp (f := fun q : Ω × (ℂ × ℂ) => (q.1, q.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul (measurable_const.indicator
    (admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ r |>.preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).mul (measurable_const.indicator
    (admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ s |>.preimage
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  conv => rhs; equals fun p => ∫⁻ ω, F (ω, p) ∂P =>
    funext p
    rfl
  fun_prop

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Uniform convergence of finite-barrier mixed pair kernels off the spatial diagonal. -/

/-- For two arbitrary compatible admissible regularizations, a finite coarse-barrier mixed
two-root kernel converges uniformly off the spatial diagonal to the same kernel for every choice
of fine-cutoff family. This is the finite-barrier comparison used before removing the growing
barrier tail. -/
theorem compatible_finite_mixed_pair_kernel_tendsto_uniformly
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [Nonempty (Fin n)]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ)
    (Y Z : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hZ : IsAdmissibleLogRegularization P U dens ε₁ Z)
    (hYZ : IsCompatibleAdmissibleRegularizations P U ε₀ ε₁ Y Z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (S : Set (ℂ × ℂ)) (hS : IsCompact S) (hSK : S ⊆ K ×ˢ K)
    (s : ℝ) (hs : 0 < s)
    (hsep : ∀ p ∈ S, s ≤ ‖p.1 - p.2‖)
    (scale : Fin n → ℕ)
    (hscale : ∀ i, Real.exp (-scale i) ≤ min ε₀ ε₁)
    (center : (ℂ × ℂ) → Fin n → ℂ)
    (hcenter : ∀ p ∈ S, ∀ i, center p i ∈ K)
    (hv : ∀ p ∈ S, ∀ i, 1 ≤ gaussianVariance P
      (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center p i)))
    (barrier : Fin n → ℝ) (b₁ b₂ : Bool)
    (Γ : Set ℝ) (B : ℝ) (hB : 0 ≤ B) (hΓ : ∀ γ ∈ Γ, |γ| ≤ B) :
    ∃ H : ℂ → ℂ → ℝ, ContinuousOn (Function.uncurry H) (U ×ˢ U) ∧
    ∃ coarseKernel : ℕ → ℂ → ℂ → ℝ, ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ,
        0 < ε → ε ≤ min δ (min ε₀ ε₁) →
        0 < ε' → ε' ≤ min δ (min ε₀ ε₁) →
        ∀ γ ∈ Γ, ∀ p ∈ S,
          |Real.exp (γ ^ 2 * gaussianCovariance P
              (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1)
              (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) *
              (∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-scale i)) (center p i)) barrier
                (fun i => γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center p i))
                    (fun ω => if b₁ then Y ω ε p.1 else Z ω ε p.1) +
                  γ * gaussianCovariance P
                    (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center p i))
                    (fun ω => if b₂ then Y ω ε' p.2 else Z ω ε' p.2)) ω ∂P) -
            Real.exp (γ ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2)) *
              (∫ ω, gaussianRectangleIndicator
                (fun ω i => Y ω (Real.exp (-(scale i : ℝ))) (center p i)) barrier
                (fun i => γ * coarseKernel (scale i) p.1 (center p i) +
                  γ * coarseKernel (scale i) p.2 (center p i)) ω ∂P)| < η := by
  obtain ⟨H, hH, hwick⟩ := compatible_mixed_off_diagonal_wick_factor_tendsto_uniformly
    P U dens ε₀ ε₁ Y Z hY hZ hYZ K hK hKU s hs S hS
    (fun p hp => ⟨(hSK hp).1, (hSK hp).2, hsep p hp⟩) b₁ b₂ Γ B hΓ
  have hrootX : ∀ p ∈ S, p.1 ∈ K := fun p hp => (hSK hp).1
  have hrootY : ∀ p ∈ S, p.2 ∈ K := fun p hp => (hSK hp).2
  obtain ⟨coarseKernel, hprob⟩ :=
    compatible_finite_coarse_double_root_barrier_probability_tendsto_uniformly
      P U dens ε₀ ε₁ Y Z hY hZ hYZ K hK hKU S Prod.fst Prod.snd
      hrootX hrootY scale center hcenter hscale hv b₁ b₂ barrier Γ B hB hΓ
  let S' := Γ ×ˢ S
  let limCov : ℂ × ℂ → ℝ := fun p =>
    Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2
  let F : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun ε ε' q =>
    Real.exp (q.1 ^ 2 * gaussianCovariance P
      (fun ω => if b₁ then Y ω ε q.2.1 else Z ω ε q.2.1)
      (fun ω => if b₂ then Y ω ε' q.2.2 else Z ω ε' q.2.2))
  let F₀ : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun _ _ q =>
    Real.exp (q.1 ^ 2 * limCov q.2)
  let G : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun ε ε' q =>
    ∫ ω, gaussianRectangleIndicator
      (fun ω i => Y ω (Real.exp (-scale i)) (center q.2 i)) barrier
      (fun i => q.1 * gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center q.2 i))
          (fun ω => if b₁ then Y ω ε q.2.1 else Z ω ε q.2.1) +
        q.1 * gaussianCovariance P
          (fun ω => Y ω (Real.exp (-(scale i : ℝ))) (center q.2 i))
          (fun ω => if b₂ then Y ω ε' q.2.2 else Z ω ε' q.2.2)) ω ∂P
  let G₀ : ℝ → ℝ → ℝ × (ℂ × ℂ) → ℝ := fun _ _ q =>
    ∫ ω, gaussianRectangleIndicator
      (fun ω i => Y ω (Real.exp (-(scale i : ℝ))) (center q.2 i)) barrier
      (fun i => q.1 * coarseKernel (scale i) q.2.1 (center q.2 i) +
        q.1 * coarseKernel (scale i) q.2.2 (center q.2 i)) ω ∂P
  have hSsub : S ⊆ U ×ˢ U := by
    intro p hp
    exact ⟨hKU (hrootX p hp), hKU (hrootY p hp)⟩
  have hdist : Continuous fun p : ℂ × ℂ => ‖p.1 - p.2‖ := by fun_prop
  have hdistpos : ∀ p ∈ S, 0 < ‖p.1 - p.2‖ := by
    intro p hp
    exact lt_of_lt_of_le hs (hsep p hp)
  have hinv : ContinuousOn (fun p => ‖p.1 - p.2‖⁻¹) S :=
    hdist.continuousOn.inv₀ (fun p hp => ne_of_gt (hdistpos p hp))
  have harg : ContinuousOn (fun p => 1 / ‖p.1 - p.2‖) S := by
    simpa using hinv
  have hlog : ContinuousOn (fun p => Real.log (1 / ‖p.1 - p.2‖)) S :=
    ContinuousOn.comp' Real.continuousOn_log harg (by
      intro p hp
      exact ne_of_gt (one_div_pos.mpr (hdistpos p hp)))
  have hlimCov : ContinuousOn limCov S := by
    dsimp [limCov]
    have hHcont : ContinuousOn (fun p => H p.1 p.2) S := hH.mono hSsub
    exact hlog.add hHcont
  obtain ⟨R, hR⟩ := hS.bddAbove_image hlimCov.abs
  let C : ℝ := max 0 R
  have hC := le_max_left 0 R
  have hlimCovAbs : ∀ p ∈ S, |limCov p| ≤ C := by
    intro p hp
    exact (hR ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let M : ℝ := Real.exp (B ^ 2 * C)
  have hF : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ,
      0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ → ∀ q ∈ S',
        |F ε ε' q - F₀ 0 0 q| < η := by
    intro η hη
    obtain ⟨δ, hδ, hclose⟩ := hwick η hη
    refine ⟨min δ (min ε₀ ε₁), lt_min hδ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
    intro ε ε' hε hεcut hε' hε'cut q hq
    rcases q with ⟨γ, p⟩
    rcases hq with ⟨hγ, hp⟩
    have h := hclose ε ε' hε (hεcut) hε' (hε'cut) γ hγ p hp
    simpa [F, F₀, limCov] using h
  have hG : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε' : ℝ,
      0 < ε → ε ≤ δ → 0 < ε' → ε' ≤ δ → ∀ q ∈ S',
        |G ε ε' q - G₀ 0 0 q| < η := by
    intro η hη
    obtain ⟨δ, hδ, hclose⟩ := hprob η hη
    refine ⟨min δ (min ε₀ ε₁), lt_min hδ (lt_min hY.cutoffPositive hZ.cutoffPositive), ?_⟩
    intro ε ε' hε hεcut hε' hε'cut q hq
    rcases q with ⟨γ, p⟩
    rcases hq with ⟨hγ, hp⟩
    have h := hclose ε ε' hε (hεcut) hε' (hε'cut) γ hγ p hp
    simpa [G, G₀] using h
  have hF₀ : ∀ q ∈ S', |F₀ 0 0 q| ≤ M := by
    intro q hq
    rcases q with ⟨γ, p⟩
    rcases hq with ⟨hγ, hp⟩
    have hγsq : γ ^ 2 ≤ B ^ 2 := by
      apply sq_le_sq.2
      simpa [abs_of_nonneg hB] using hΓ γ hγ
    have hlimle := (le_abs_self _).trans (hlimCovAbs p hp)
    simp only [F₀, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hG₀ : ∀ q ∈ S', |G₀ 0 0 q| ≤ 1 := by
    intro q hq
    rcases q with ⟨γ, p⟩
    rcases hq with ⟨_hγ, hp⟩
    let W : Ω → Fin n → ℝ := fun ω i => Y ω (Real.exp (-scale i)) (center p i)
    simpa [G₀, W] using integral_gaussianRectangleIndicator_abs_le_one P W (by
      apply hY.gaussian n (fun i => (Real.exp (-scale i), center p i))
      intro i
      exact ⟨Real.exp_pos _, le_trans (hscale i) (min_le_left _ _)⟩) barrier
      _
  refine ⟨H, hH, coarseKernel, ?_⟩
  intro η hη
  obtain ⟨δ', hδ', hprod'⟩ := tendsto_uniformlyOn_product_of_tendsto_uniformlyOn
    S' M (by positivity) F F₀ G G₀ hF hG hF₀ hG₀ η hη
  refine ⟨δ', hδ', ?_⟩
  intro ε ε' hε hεcut hε' hε'cut γ hγ p hp
  have h := hprod' ε ε' hε (le_trans hεcut (min_le_left _ _)) hε' (le_trans hε'cut (min_le_left _ _)) (γ, p) ⟨hγ, hp⟩
  assumption

/-! Fatou transfers a uniform L¹ Cauchy bound to a limit in measure. -/

/-- If a real family is uniformly Cauchy in expected absolute difference and converges in
measure, its distance in expected absolute value to the limit obeys the same eventual bound. -/
theorem lintegral_abs_sub_limit_le_of_uniform_l1_cauchy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : ℝ → Ω → ℝ) (G : Ω → ℝ)
    (hFmeas : ∀ r, Measurable (F r))
    (hFG : TendstoInMeasure P F atTop G)
    (r R C : ℝ)
    (hbound : ∀ s, R ≤ s →
      ∫⁻ ω, ENNReal.ofReal |F r ω - F s ω| ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal |F r ω - G ω| ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨ns, hnsTop, hseqMeasure⟩ := hFG.exists_seq_tendstoInMeasure_atTop
  obtain ⟨nsub, hnsub, hae⟩ := hseqMeasure.exists_seq_tendsto_ae
  let ms := ns ∘ nsub
  let Q : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal |F r ω - F (ms n) ω|
  have hQlim : ∀ᵐ ω ∂P, Tendsto (Q · ω) atTop
      (𝓝 (ENNReal.ofReal |F r ω - G ω|)) := by
    filter_upwards [hae] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hω).abs
  have hliminf : (fun ω => liminf (Q · ω) atTop) =ᵐ[P]
      fun ω => ENNReal.ofReal |F r ω - G ω| := by
    filter_upwards [hQlim] with ω hω
    exact hω.liminf_eq
  have hIntegralBound : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, Q n ω ∂P ≤ ENNReal.ofReal C := by
    filter_upwards [((hnsTop.comp hnsub.tendsto_atTop).eventually (eventually_ge_atTop R))] with n hn
    simpa [Q, ms] using hbound _ hn
  exact lintegral_congr_ae hliminf.symm ▸ le_trans (lintegral_liminf_le (by
    intro n
    exact ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hFmeas r).sub (hFmeas _))))) (liminf_le_of_frequently_le' hIntegralBound.frequently)

/-! Uniform Fatou passage from cutoff-to-cutoff L¹ Cauchy bounds to a specified limit. -/

/-! Fixed integrable changes of measure preserve convergence in measure. -/

/-- Convergence in measure is preserved by a fixed integrable density. This is the fixed-size
tilt passage needed when a GMC cutoff converges under a Gaussian change of measure. -/
theorem tendstoInMeasure_withDensity_of_lintegral_lt_top
    {α ι E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [PseudoEMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure α} {l : Filter ι} {f : ι → α → E} {g : α → E}
    (ρ : α → ℝ≥0∞) (hρ : ∫⁻ x, ρ x ∂μ < ∞)
    (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (hconv : TendstoInMeasure μ f l g) :
    TendstoInMeasure (μ.withDensity ρ) f l g := by
  intro ε hε
  have hEq : (fun i => (μ.withDensity ρ) {x | ε ≤ edist (f i x) (g x)}) =
      fun i => ∫⁻ x in {x | ε ≤ edist (f i x) (g x)}, ρ x ∂μ := by
    funext i
    exact withDensity_apply ρ (by
      measurability)
  exact hEq ▸ tendsto_setLIntegral_zero (ne_of_lt hρ) (hconv ε hε)

end DOZZ.Proofs
