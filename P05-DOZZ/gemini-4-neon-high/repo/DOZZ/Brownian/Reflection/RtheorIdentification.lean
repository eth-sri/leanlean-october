/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Reflection.RtheorAnalytic
public import DOZZ.Statements.Brownian.IsReflectionData
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Defs.UnitVolumeStructureConstant
public import DOZZ.Statements.Defs.ExtendedSeiberg3
import DOZZ.Brownian.Reflection.PositiveFinite
import DOZZ.Complex.Basic
import DOZZ.DOZZAlgebra.ReflectionShifts
import DOZZ.DOZZAlgebra.ReflectionLimit
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DOZZ.Brownian.Reflection.WitnessIndependence
import DOZZ.Brownian.ReflectionPoleIsolation
import DOZZ.Roots.Existence
import DOZZ.GMC.Assembly.AdmissibleGMC

/-! `R = R^DOZZ` from the shift equations ([KRV, §10.6]). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- The dual-shift denominator, in the form of the DOZZ dual shift. -/
noncomputable def reflectionDualShiftDenom (γ : ℝ) (w : ℂ) : ℂ :=
  lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) * lFun (2 * w / γ) * lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * w / γ)

/-- The multiplier of the DOZZ dual shift. -/
noncomputable def reflectionDOZZDualConst (γ μ : ℝ) : ℂ :=
  ((dozzBase γ μ : ℝ) : ℂ) ^ ((4 / γ ^ 2 : ℝ) : ℂ) / lFun ((4 / γ ^ 2 : ℝ) : ℂ)

/-- The dual-shift denominator vanishes only on a codiscrete exceptional set, when `4/γ²` is not
an integer. -/
theorem reflectionDualShiftDenom_ne_zero {γ : ℝ} (hγ : 0 < γ)
    (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) :
    ∀ᶠ w in Filter.codiscrete ℂ, reflectionDualShiftDenom γ w ≠ 0 := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have h0 : lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    lFun_ne_zero_of_forall_ne_int fun n hn => hγk (-n) <| by
      have hn' : -(4 / γ ^ 2) = (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith only [hn']
  filter_upwards [eventually_affine_lFun_ne_zero (c := 2 / (γ : ℂ)) (d := 0) (div_ne_zero two_ne_zero hγc),
    eventually_affine_lFun_ne_zero (c := -(2 / (γ : ℂ))) (d := 2 + ((4 / γ ^ 2 : ℝ) : ℂ))
      (neg_ne_zero.mpr (div_ne_zero two_ne_zero hγc))] with w hw1 hw2
  refine mul_ne_zero (mul_ne_zero h0 ?_) ?_
  · convert hw1 using 2; ring
  · convert hw2 using 2; ring

/-- The DOZZ dual multiplier is nonzero when `4/γ²` is not an integer. -/
theorem reflectionDOZZDualConst_ne_zero {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hγk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n) : reflectionDOZZDualConst γ μ ≠ 0 :=
  div_ne_zero
    ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by exact_mod_cast (div_pos four_pos (pow_pos hγ 2)).ne')).mpr
      (by exact_mod_cast (dozzBase_pos hγ hγ2 hμ).ne'))
    (lFun_ne_zero_of_forall_ne_int fun n hn => hγk n (by exact_mod_cast hn))

/-- Irrationality of `γ²` excludes integer values of `4/γ²`. -/
theorem four_div_sq_ne_int_of_irrational {γ : ℝ} (hγirr : Irrational (γ ^ 2)) (n : ℤ) :
    4 / γ ^ 2 ≠ n := fun h => by
  have hγ1 : γ ≠ 0 := fun h0 => hγirr.ne_zero (by rw [h0]; ring)
  have hmul : γ ^ 2 * (n : ℝ) = 4 := by rw [← h]; field_simp
  have hn0 : (n : ℝ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; norm_num at hmul
  exact hγirr ⟨4 / n, by push_cast; exact (eq_div_of_mul_eq hn0 hmul).symm⟩

private lemma continuousAt_gamma_comp {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x)
    (h : ∀ m : ℕ, f x ≠ -m) : ContinuousAt (fun t => Real.Gamma (f t)) x :=
  (Real.differentiableAt_Gamma h).continuousAt.comp hf

private lemma continuousAt_reflectionDOZZ_gamma {γ₀ μ α : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ < 2)
    (hμ : 0 < μ) (hα : γ₀ / 2 < α ∧ α < Q γ₀) (hPole : ReflectionPoleFree γ₀ α) :
    ContinuousAt (fun γ : ℝ => reflectionDOZZ γ μ (α : ℂ)) γ₀ := by
  have hev : (fun γ : ℝ =>
      ((-(dozzBase γ μ ^ reflectionExponent γ α) *
        (Real.Gamma (-(γ * (Q γ - α) / 2)) / Real.Gamma (γ * (Q γ - α) / 2)) *
        (Real.Gamma (-reflectionExponent γ α) / Real.Gamma (reflectionExponent γ α)) : ℝ) : ℂ))
      =ᶠ[𝓝 γ₀] fun γ : ℝ => reflectionDOZZ γ μ (α : ℂ) := by
    filter_upwards [Ioo_mem_nhds hγ₀ hγ₀2] with γ hγ
    exact (reflectionDOZZ_ofReal γ μ α hγ.1 hγ.2 hμ).symm
  refine ContinuousAt.congr ?_ hev
  apply Complex.continuous_ofReal.continuousAt.comp
  have hq : 0 < γ₀ ^ 2 / 4 := by positivity
  have hq1 : 0 < 1 - γ₀ ^ 2 / 4 := by linarith only [pow_lt_pow_left₀ hγ₀2 hγ₀.le two_ne_zero]
  have hQ : ContinuousAt (fun γ : ℝ => Q γ) γ₀ := by
    unfold Q; exact (continuousAt_const.div continuousAt_id hγ₀.ne').add (continuousAt_id.div_const 2)
  have hp : ContinuousAt (fun γ : ℝ => reflectionExponent γ α) γ₀ := by
    unfold reflectionExponent; exact (continuousAt_const.mul (hQ.sub continuousAt_const)).div continuousAt_id hγ₀.ne'
  have ht : ContinuousAt (fun γ : ℝ => γ * (Q γ - α) / 2) γ₀ :=
    (continuousAt_id.mul (hQ.sub continuousAt_const)).div_const 2
  have hpos := (reflectionExponent_in_subcritical_range γ₀ α hγ₀ hα).2.1
  have htα := reflectionGammaArg_mem_Ioo hγ₀ hα
  have hdb : ContinuousAt (fun γ : ℝ => dozzBase γ μ) γ₀ := by
    have heq : (fun γ : ℝ => dozzBase γ μ) = fun γ =>
        Real.pi * μ * (Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4)) := by
      funext γ; rw [dozzBase, lFun_gammaSq_real, Complex.ofReal_re]
    rw [heq]
    exact continuousAt_const.mul ((continuousAt_gamma_comp (by fun_prop) fun m hm => by
      linarith [Nat.cast_nonneg (α := ℝ) m]).div
      (continuousAt_gamma_comp (by fun_prop) fun m hm => by linarith [Nat.cast_nonneg (α := ℝ) m])
      (Real.Gamma_pos_of_pos hq1).ne')
  have hG1 := continuousAt_gamma_comp ht.neg fun m hm => by
    have hm' : γ₀ * (Q γ₀ - α) / 2 = m := by linarith only [hm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp at hm'; linarith only [hm', htα.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith only [hm', this, htα.2]
  have hG2 := continuousAt_gamma_comp ht fun m hm => by linarith [Nat.cast_nonneg (α := ℝ) m, htα.1]
  have hG3 := continuousAt_gamma_comp hp.neg fun m hm => by
    have hpm : reflectionExponent γ₀ α = m := by linarith only [hm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp at hpm; linarith only [hpm, hpos]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
      exact hPole k (by push_cast at hpm ⊢; linarith only [hpm])
  have hG4 := continuousAt_gamma_comp hp fun m hm => by linarith [Nat.cast_nonneg (α := ℝ) m, hpos]
  exact ((hdb.rpow hp (Or.inl (dozzBase_pos hγ₀ hγ₀2 hμ).ne')).neg.mul
    (hG1.div hG2 (Real.Gamma_pos_of_pos htα.1).ne')).mul
    (hG3.div hG4 (Real.Gamma_pos_of_pos hpos).ne')

/-- **`R = R^DOZZ` off the poles**, from the statements
`DOZZ.reflectionR_first_shift_meromorphic`, `DOZZ.reflectionR_dual_shift_unknown_constant` and
`DOZZ.reflection_endpoint_and_gamma_continuity` (taken verbatim, at universe `0`). -/
theorem reflection_Rtheor_off_poles_of_shift_equations
    (hFirst : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
        (M : Ω → Measure ℂ) (γ μ : ℝ)
        (_ : 0 < γ) (_ : γ < 2) (_ : 0 < μ)
        (_ : IsEquatorGFF P X) (_ : IsGMCOf P X γ M),
        ∃ B : ℝ → Ω → BrownianPath ×
            BrownianPath,
          ∃ Z : Ω → Measure ℝ,
            IsSourceLateralProjection P X γ M Z ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                IsReflectionData P γ α (B α) Z) ∧
                ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
                  MeromorphicOn R {z | |z.im| < h} ∧
                  (∀ α : ℝ, γ / 2 < α → α < Q γ →
                    R (α : ℂ) =
                      (reflectionR P γ μ α (B α) Z : ℂ)) ∧
                  ∀ᶠ z in codiscrete ℂ,
                    R (z - γ / 2) =
                      -(μ * Real.pi : ℂ) * R z /
                        (lFun (-((γ : ℂ) ^ 2) / 4) *
                          lFun ((γ : ℂ) * z / 2 - (γ : ℂ) ^ 2 / 4) *
                          lFun (2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * z / 2)))
    (hDual : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
        (M : Ω → Measure ℂ) (γ μ : ℝ)
        (_ : 0 < γ) (_ : γ < 2) (_ : Irrational (γ ^ 2)) (_ : 0 < μ)
        (_ : IsEquatorGFF P X) (_ : IsGMCOf P X γ M),
        ∃ B : ℝ → Ω → BrownianPath ×
            BrownianPath,
          ∃ Z : Ω → Measure ℝ,
            IsSourceLateralProjection P X γ M Z ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                IsReflectionData P γ α (B α) Z) ∧
                ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
                  MeromorphicOn R {z | |z.im| < h} ∧
                  (∀ α : ℝ, γ / 2 < α → α < Q γ →
                    R (α : ℂ) =
                      (reflectionR P γ μ α (B α) Z : ℂ)) ∧
                  ∃ cγ : ℂ, cγ ≠ 0 ∧
                    cγ = ((γ : ℂ) ^ 2 / 4) * (μ * Real.pi : ℂ) * R γ ∧
                    ∀ᶠ z in codiscrete ℂ,
                      R z = -cγ * R (z + 2 / γ) /
                        (lFun (-4 / (γ : ℂ) ^ 2) * lFun (2 * z / γ) *
                          lFun (2 + 4 / (γ : ℂ) ^ 2 - 2 * z / γ)))
    (hCont : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (_ : IsEquatorGFF P X)
        (μ : ℝ) (_ : 0 < μ)
        (_ : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ)),
        ∃ B : ℝ → ℝ → Ω →
            BrownianPath × BrownianPath,
          ∃ Z : ℝ → Ω → Measure ℝ,
            (∀ γ, 0 < γ → γ < 2 →
              IsSourceLateralProjection P X γ (M γ) (Z γ) ∧
                ∀ α, γ / 2 < α → α < Q γ →
                  IsReflectionData P γ α (B γ α) (Z γ)) ∧
              (∀ γ, 0 < γ → γ < 2 →
                Tendsto (fun α : ℝ =>
                  reflectionBarR P γ α (B γ α) (Z γ))
                  (𝓝[<] (Q γ)) (𝓝 1) ∧
                Tendsto (fun α : ℝ =>
                  reflectionR P γ μ α (B γ α) (Z γ))
                  (𝓝[<] (Q γ)) (𝓝 (-1))) ∧
              (∀ K : Set (ℝ × ℝ), IsCompact K →
                (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
                  ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
                    ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
                      ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K)) ∧
              ∀ K : Set (ℝ × (Fin 3 → ℝ)), IsCompact K →
                (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧
                  ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) →
                  ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1
                    (q.2 0) (q.2 1) (q.2 2)) K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ μ α : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : γ / 2 < α ∧ α < Q γ) (hPole : ReflectionPoleFree γ α)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) :
    (reflectionR P γ μ α B Z : ℂ) = reflectionDOZZ γ μ (α : ℂ) := by
  obtain ⟨-, Ω₀, _, P₀, X₀, -, hX₀, -⟩ := dozz_existence 1 one_pos one_lt_two
  have hMex : ∀ g : ℝ, ∃ M : Ω₀ → Measure ℂ, 0 < g → g < 2 → IsGMCOf P₀ X₀ g M := fun g => by
    by_cases hg : 0 < g ∧ g < 2
    · obtain ⟨-, M, -, hM⟩ := equatorGFF_circle_average_GMC_exists P₀ X₀ hX₀ g hg.1 hg.2
      exact ⟨M, fun _ _ => hM⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose M₀ hM₀ using hMex
  obtain ⟨B₀, Z₀, hData₀, hEnd₀, hCont₀, -⟩ := hCont P₀ X₀ M₀ hX₀ μ hμ hM₀
  rw [reflectionR_eq_of_isReflectionData P P₀ γ μ α B Z (B₀ γ α) (Z₀ γ) hData
    ((hData₀ γ hγ hγ2).2 α hα.1 hα.2)]
  -- Proof for irrational g²
  have hIrr : ∀ g : ℝ, 0 < g → g < 2 → Irrational (g ^ 2) → ∀ a : ℝ, g / 2 < a → a < Q g →
      ReflectionPoleFree g a →
        (reflectionR P₀ g μ a (B₀ g a) (Z₀ g) : ℂ) = reflectionDOZZ g μ (a : ℂ) := by
    intro g hg hg2 hirr a ha1 ha2 hPole'
    have hD₀ := (hData₀ g hg hg2).2
    obtain ⟨B₁, Z₁, -, hD₁, h₁, hh₁, R₁, hR₁, hR₁α, hshift₁⟩ :=
      hFirst P₀ X₀ (M₀ g) g μ hg hg2 hμ hX₀ (hM₀ g hg hg2)
    obtain ⟨B₂, Z₂, -, hD₂, h₂, hh₂, R₂, hR₂, hR₂α, c, -, -, hshift₂⟩ :=
      hDual P₀ X₀ (M₀ g) g μ hg hg2 hirr hμ hX₀ (hM₀ g hg hg2)
    have hR₁' : ∀ b, g / 2 < b → b < Q g → R₁ (b : ℂ) = (reflectionR P₀ g μ b (B₀ g b) (Z₀ g) : ℂ) :=
      fun b h1 h2 => by
        rw [hR₁α b h1 h2, reflectionR_eq_of_isReflectionData P₀ P₀ g μ b (B₁ b) Z₁ (B₀ g b) (Z₀ g)
          (hD₁ b h1 h2) (hD₀ b h1 h2)]
    have hR₂' : ∀ b, g / 2 < b → b < Q g → R₂ (b : ℂ) = (reflectionR P₀ g μ b (B₀ g b) (Z₀ g) : ℂ) :=
      fun b h1 h2 => by
        rw [hR₂α b h1 h2, reflectionR_eq_of_isReflectionData P₀ P₀ g μ b (B₂ b) Z₂ (B₀ g b) (Z₀ g)
          (hD₂ b h1 h2) (hD₀ b h1 h2)]
    have hBar : ContinuousOn (fun b => reflectionBarR P₀ g b (B₀ g b) (Z₀ g)) (Ioo (g / 2) (Q g)) := by
      intro b hb
      set m := min (b - g / 2) (Q g - b)
      have hm : 0 < m := lt_min (sub_pos.mpr hb.1) (sub_pos.mpr hb.2)
      have hon := (hCont₀ ({g} ×ˢ Icc (b - m / 2) (b + m / 2))
        (isCompact_singleton.prod isCompact_Icc) fun q hq => by
          rcases hq with ⟨hq1, hq2⟩
          rw [show q.1 = g from hq1]
          exact ⟨hg, hg2, by linarith [hq2.1, min_le_left (b - g / 2) (Q g - b)],
            by linarith [hq2.2, min_le_right (b - g / 2) (Q g - b)]⟩).1
      exact ((hon.comp (Continuous.prodMk_right g).continuousOn fun x hx => ⟨rfl, hx⟩).continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    have hhalfQ : g / 2 + g / 2 < Q g := by
      have : g / 2 < 2 / g := (div_lt_div_iff₀ two_pos hg).mpr (mul_self_lt_mul_self hg.le hg2)
      unfold Q; linarith
    have hQ : g / 2 < Q g := by linarith
    have hh : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    have hsub₁ : horizontalStrip (min h₁ h₂) ⊆ {z : ℂ | |z.im| < h₁} := fun _ hz => by
      simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢; exact lt_of_lt_of_le hz (min_le_left _ _)
    have hsub₂ : horizontalStrip (min h₁ h₂) ⊆ {z : ℂ | |z.im| < h₂} := fun _ hz => by
      simp only [horizontalStrip, mem_ofPred_eq] at hz ⊢; exact lt_of_lt_of_le hz (min_le_right _ _)
    set RD := reflectionDOZZ g μ
    set F : ℂ → ℂ := fun w => R₁ w / RD w
    have hFm : MeromorphicOn F (horizontalStrip (min h₁ h₂)) :=
      (hR₁.mono_set hsub₁).div ((meromorphicOn_reflectionDOZZ g μ hg hg2 hμ).mono_set (subset_univ _))
    have hR₁₂ : ∀ z ∈ horizontalStrip (min h₁ h₂), R₁ =ᶠ[𝓝[≠] z] R₂ := by
      have hx₀ : (g / 2 + Q g) / 2 ∈ Ioo (g / 2) (Q g) := ⟨by linarith, by linarith⟩
      have hmem := ofReal_mem_horizontalStrip hh ((g / 2 + Q g) / 2)
      exact eventuallyEq_nhdsNE_of_isPreconnected (convex_horizontalStrip _).isPreconnected
        (hR₁.mono_set hsub₁) (hR₂.mono_set hsub₂) hmem
        (eventuallyEq_nhdsNE_of_eq_on_Ioo hx₀ (hR₁ _ (hsub₁ hmem)) (hR₂ _ (hsub₂ hmem))
          fun y hy => (hR₁' y hy.1 hy.2).trans (hR₂' y hy.1 hy.2).symm)
    have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have hDen1 : ∀ᶠ w in codiscrete ℂ, lFun (-((g : ℂ) ^ 2 / 4)) *
        lFun ((g : ℂ) * w / 2 - (g : ℂ) ^ 2 / 4) * lFun (2 + (g : ℂ) ^ 2 / 2 - (g : ℂ) * w / 2) ≠ 0 := by
      have hq : 0 < g ^ 2 / 4 := by positivity
      have hq1 : g ^ 2 / 4 < 1 := by linarith only [pow_lt_pow_left₀ hg2 hg.le two_ne_zero]
      have h0 : lFun (-((g : ℂ) ^ 2 / 4)) ≠ 0 := lFun_ne_zero_of_forall_ne_int fun n hn => by
        have hn' : -(g ^ 2 / 4) = (n : ℝ) := by exact_mod_cast hn
        rcases lt_trichotomy n 0 with hlt | rfl | hgt
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith only [hn', this, hq1]
        · rw [Int.cast_zero] at hn'; linarith only [hn', hq]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
          linarith only [hn', this, hq]
      filter_upwards [eventually_affine_lFun_ne_zero (c := (g : ℂ) / 2) (d := -((g : ℂ) ^ 2 / 4))
          (div_ne_zero hgc two_ne_zero),
        eventually_affine_lFun_ne_zero (c := -((g : ℂ) / 2)) (d := 2 + (g : ℂ) ^ 2 / 2)
          (neg_ne_zero.mpr (div_ne_zero hgc two_ne_zero))] with w hw1 hw2
      exact mul_ne_zero (mul_ne_zero h0 (by convert hw1 using 2; ring)) (by convert hw2 using 2; ring)
    have hp₁ : ∀ z ∈ horizontalStrip (min h₁ h₂),
        (fun w => F (w + ((g / 2 : ℝ) : ℂ))) =ᶠ[𝓝[≠] z] F := fun z _ => by
      have hK : -(μ * Real.pi : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hμ.ne') (by exact_mod_cast Real.pi_ne_zero))
      have hper := div_comp_sub_eq_of_shift (f := R₁) (g := RD) hK
        (hshift₁.mono fun w hw => by rw [hw, neg_div]) (reflectionDOZZ_shift_b hg hg2 hμ) hDen1
      filter_upwards [eventually_nhdsNE_of_eventually_codiscrete
        (eventually_codiscrete_comp_add hper ((g : ℂ) / 2)) z] with w hw
      rw [show ((g / 2 : ℝ) : ℂ) = (g : ℂ) / 2 by push_cast; ring]
      simpa only [F, RD, add_sub_cancel_right] using hw.symm
    have hgk := four_div_sq_ne_int_of_irrational hirr
    have hdual : ∀ᶠ w in codiscrete ℂ, R₂ w / RD w =
        c / reflectionDOZZDualConst g μ * (R₂ (w + 2 / g) / RD (w + 2 / g)) := by
      refine div_eq_mul_div_comp_add_of_shift (reflectionDOZZDualConst_ne_zero hg hg2 hμ hgk)
        (hshift₂.mono fun w hw => by
          have e1 : (-4 / (g : ℂ) ^ 2) = -((4 / g ^ 2 : ℝ) : ℂ) := by push_cast; ring
          have e2 : (2 + 4 / (g : ℂ) ^ 2 - 2 * w / g) = 2 + ((4 / g ^ 2 : ℝ) : ℂ) - 2 * w / g := by
            push_cast; ring
          rw [hw, e1, e2])
        ((reflectionDOZZ_shift_binv hg hg2 (fun k hk => hgk k (by exact_mod_cast hk)) hμ).mono
          fun w hw => hw)
        (reflectionDualShiftDenom_ne_zero hg hgk)
    set κ := c / reflectionDOZZDualConst g μ
    have hq : ∀ z ∈ horizontalStrip (min h₁ h₂),
        F =ᶠ[𝓝[≠] z] fun w => κ * F (w + ((2 / g : ℝ) : ℂ)) := fun z hz => by
      have h2 := (tendsto_add_const_nhdsNE z ((2 / g : ℝ) : ℂ)).eventually
        (hR₁₂ _ (add_ofReal_mem_horizontalStrip hz _))
      filter_upwards [hR₁₂ z hz, h2, eventually_nhdsNE_of_eventually_codiscrete hdual z] with w hw1 hw2 hw3
      dsimp only [F]
      rw [hw1, hw3, hw2, show ((2 / g : ℝ) : ℂ) = 2 / (g : ℂ) by push_cast; ring]
    have hκ : κ = 1 := quasiPeriod_multiplier_eq_one hh hFm (by positivity : (0 : ℝ) < g / 2)
      (fun z hz => (hp₁ z hz).symm) hq hhalfQ
      (continuousOn_reflectionDOZZRatio g μ hg hg2 hμ _ hBar)
      (fun x hx => reflectionDOZZRatio_pos g μ x _ hg hg2 hμ ⟨hx.1, hx.2⟩
        (reflectionBarR_positive_finite P₀ g x hg hg2 ⟨hx.1, hx.2⟩ (B₀ g x) (Z₀ g) (hD₀ x hx.1 hx.2)).1)
      (fun x hx => by
        filter_upwards [reflectionPoleFree_eventually_nhdsNE hg x,
          nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hpole hy
        rw [show F (y : ℂ) = R₁ (y : ℂ) / RD (y : ℂ) from rfl, hR₁' y hy.1 hy.2]
        exact reflectionR_div_reflectionDOZZ P₀ g μ y (B₀ g y) (Z₀ g) hg hg2 hμ ⟨hy.1, hy.2⟩ hpole)
    have hp₂ : ∀ z ∈ horizontalStrip (min h₁ h₂),
        (fun w => F (w + ((2 / g : ℝ) : ℂ))) =ᶠ[𝓝[≠] z] F := fun z hz =>
      (hq z hz).mono fun w hw => by dsimp only; rw [hw, hκ, one_mul]
    obtain ⟨c₀, hc₀, -⟩ := meromorphicOn_strip_constant_of_dense_periods (min h₁ h₂) hh F hFm
      (g / 2) (2 / g) (by positivity) (by positivity)
      (fun q hq' => hirr ⟨4 * q, by push_cast; rw [← hq']; field_simp; norm_num⟩) hp₁ hp₂
    have hleft : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[<] (Q g)) (𝓝[≠] ((Q g : ℝ) : ℂ)) :=
      (tendsto_ofReal_nhdsNE (Q g)).mono_left (nhdsWithin_mono _ fun _ hy => ne_of_lt hy)
    have hratio : Tendsto (fun y : ℝ => F (y : ℂ)) (𝓝[<] (Q g)) (𝓝 1) := by
      have hnum : Tendsto (fun y : ℝ => (reflectionR P₀ g μ y (B₀ g y) (Z₀ g) : ℂ))
          (𝓝[<] (Q g)) (𝓝 (-1)) := by
        have h := (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp (hEnd₀ g hg hg2).2
        rwa [Complex.ofReal_neg, Complex.ofReal_one] at h
      have h := hnum.div ((reflectionDOZZ_tendsto_Q hg hg2 hμ).comp hleft) (by norm_num)
      rw [show (-1 : ℂ) / -1 = 1 by norm_num] at h
      exact h.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT hQ] with y hy
        show (reflectionR P₀ g μ y (B₀ g y) (Z₀ g) : ℂ) / RD y = R₁ y / RD y
        rw [hR₁' y hy.1 hy.2]
    have hc₁ : c₀ = 1 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((hleft.eventually (hc₀ _ (ofReal_mem_horizontalStrip hh _))).mono
        fun _ hy => hy.symm)) hratio
    have heq : ∀ᶠ y : ℝ in 𝓝[≠] a, (reflectionR P₀ g μ y (B₀ g y) (Z₀ g) : ℂ) = RD (y : ℂ) := by
      filter_upwards [(tendsto_ofReal_nhdsNE a).eventually (hc₀ _ (ofReal_mem_horizontalStrip hh a)),
        reflectionPoleFree_eventually_nhdsNE hg a,
        nhdsWithin_le_nhds (Ioo_mem_nhds ha1 ha2)] with y hy hpole hyI
      rw [hc₁] at hy
      rw [← hR₁' y hyI.1 hyI.2]
      exact (div_eq_one_iff_eq (reflectionDOZZ_ofReal_ne_zero g μ y hg hg2 hμ ⟨hyI.1, hyI.2⟩ hpole)).mp hy
    have hcont₁ : ContinuousAt (fun y : ℝ => (reflectionR P₀ g μ y (B₀ g y) (Z₀ g) : ℂ)) a :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_reflectionR_formula hg hμ ⟨ha1, ha2⟩
        hPole' (hBar.continuousAt (Ioo_mem_nhds ha1 ha2)))
    exact tendsto_nhds_unique ((hcont₁.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
      ((continuousAt_reflectionDOZZ_ofReal hg hg2 hμ ⟨ha1, ha2⟩ hPole').tendsto.mono_left
        nhdsWithin_le_nhds)
  -- Continuity in γ extends from irrational g² to all γ
  have hQ : ContinuousAt (fun g : ℝ => Q g) γ := by
    unfold Q; exact (continuousAt_const.div continuousAt_id hγ.ne').add (continuousAt_id.div_const 2)
  have hp : ContinuousAt (fun g : ℝ => reflectionExponent g α) γ := by
    unfold reflectionExponent; exact (continuousAt_const.mul (hQ.sub continuousAt_const)).div continuousAt_id hγ.ne'
  have hclosed : IsClosed (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
    have h := Nat.isClosedEmbedding_coe_real.isClosedMap (Set.range fun n : ℕ => n + 1) (isClosed_discrete _)
    rwa [← Set.range_comp] at h
  have hgood : ∀ᶠ g in 𝓝 γ,
      (0 < g ∧ g < 2 ∧ g / 2 < α ∧ α < Q g) ∧ ReflectionPoleFree g α := by
    filter_upwards [lt_mem_nhds hγ, gt_mem_nhds hγ2,
      (continuousAt_id.div_const 2).eventually_lt continuousAt_const hα.1,
      continuousAt_const.eventually_lt hQ hα.2,
      hp.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds fun ⟨n, hn⟩ => hPole n hn.symm)]
      with g h1 h2 h3 h4 h5
    exact ⟨⟨h1, h2, h3, h4⟩, fun n hn => h5 ⟨n, hn.symm⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  have hKgood : ∀ q ∈ Icc (γ - δ / 2) (γ + δ / 2) ×ˢ ({α} : Set ℝ),
      (0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) ∧ ReflectionPoleFree q.1 q.2 := by
    rintro ⟨q1, q2⟩ ⟨hq1, rfl⟩
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq1.1, hq1.2])
  have hRcont : ContinuousAt (fun g => reflectionR P₀ g μ α (B₀ g α) (Z₀ g)) γ :=
    (((hCont₀ _ (isCompact_Icc.prod isCompact_singleton) (fun q hq => (hKgood q hq).1)).2
      (fun q hq => (hKgood q hq).2)).comp (Continuous.prodMk_left α).continuousOn
      fun g hg => ⟨hg, rfl⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have : NeBot (𝓝[{x : ℝ | Irrational x}] (γ ^ 2)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_irrational _)
  have hsqrt : Tendsto Real.sqrt (𝓝[{x : ℝ | Irrational x}] (γ ^ 2)) (𝓝 γ) := by
    have h := (Real.continuous_sqrt.tendsto (γ ^ 2)).mono_left
      (nhdsWithin_le_nhds (s := {x : ℝ | Irrational x}))
    rwa [Real.sqrt_sq hγ.le] at h
  have hev : ∀ᶠ x in 𝓝[{x : ℝ | Irrational x}] (γ ^ 2),
      (reflectionR P₀ (Real.sqrt x) μ α (B₀ (Real.sqrt x) α) (Z₀ (Real.sqrt x)) : ℂ) =
        reflectionDOZZ (Real.sqrt x) μ (α : ℂ) := by
    filter_upwards [hsqrt.eventually hgood, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds (by positivity : 0 < γ ^ 2))] with x hx hirrx hx0
    exact hIrr _ hx.1.1 hx.1.2.1 (by rwa [Real.sq_sqrt hx0.le]) α hx.1.2.2.1 hx.1.2.2.2 hx.2
  exact tendsto_nhds_unique
    (((Complex.continuous_ofReal.continuousAt.comp hRcont).tendsto.comp hsqrt).congr' hev)
    ((continuousAt_reflectionDOZZ_gamma hγ hγ2 hμ hα hPole).tendsto.comp hsqrt)

end DOZZ.Proofs

end
