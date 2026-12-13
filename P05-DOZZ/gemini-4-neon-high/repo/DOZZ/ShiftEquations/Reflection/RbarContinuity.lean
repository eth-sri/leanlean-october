/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Reflection.StructureContinuity
public import DOZZ.Statements.ShiftEquations.RbarCoefficient
public import DOZZ.Statements.Brownian.ReflectionR
public import DOZZ.Statements.Brownian.ReflectionPoleFree
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.Brownian.IsReflectionData
import DOZZ.Brownian.Reflection.WitnessIndependence
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- `l` is continuous at points `x` with `x` and `1 - x` off the Gamma poles. -/
theorem continuousAt_lFun {x : ℂ} (h1 : ∀ m : ℕ, x ≠ -m) (h2 : ∀ m : ℕ, 1 - x ≠ -m) :
    ContinuousAt lFun x :=
  (Complex.differentiableAt_Gamma x h1).continuousAt.div
    ((Complex.differentiableAt_Gamma (1 - x) h2).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt) (Complex.Gamma_ne_zero h2)

theorem lFun_ne_zero {x : ℂ} (h1 : ∀ m : ℕ, x ≠ -m) (h2 : ∀ m : ℕ, 1 - x ≠ -m) :
    lFun x ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero h1) (Complex.Gamma_ne_zero h2)

/-- A real point strictly between two consecutive integers is off every pole. -/
theorem ofReal_ne_neg_nat_of_mem {r : ℝ} (h : (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1) ∨
    (1 < r ∧ r < 2)) : ∀ m : ℕ, (r : ℂ) ≠ -m := fun m hm => by
  have hr : r = -m := by exact_mod_cast hm
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [hr] at h1 h2; rcases m with _ | m <;> [norm_num at h2; (push_cast at h1; linarith)]
  · rw [hr] at h1; linarith
  · rw [hr] at h1; linarith

/-- **Joint continuity of `R̄`, and of `R` off its Gamma poles**, from the `R̄` representation. -/
theorem continuousOn_reflection_of_representation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (hX : IsEquatorGFF P X)
    (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ))
    (hBarRRepresentation : ∀ (γ : ℝ) (Mγ : Ω → Measure ℂ) (_ : 0 < γ) (_ : γ < 2) (_ : IsGMCOf P X γ Mγ)
      (I : Set ℝ) (_ : IsCompact I) (_ : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ Mγ Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P Mγ γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              ∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                (reflectionBarR P γ α (B α) Z : ℂ))
    (μ : ℝ) (hμ : 0 < μ) (B : ℝ → ℝ → Ω → BrownianPath × BrownianPath)
    (Z : ℝ → Ω → Measure ℝ)
    (hData : ∀ γ, 0 < γ → γ < 2 → ∀ α, γ / 2 < α → α < Q γ →
      IsReflectionData P γ α (B γ α) (Z γ))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) :
    ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
      ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
        ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K) := by
  have hιc : Continuous (fun q : ℝ × ℝ => (q.1, ![q.2, q.1, q.2])) :=
    continuous_fst.prodMk (continuous_pi fun i => by fin_cases i <;> [exact continuous_snd; exact continuous_fst; exact continuous_snd])
  have hCbar : ContinuousOn (fun q : ℝ × ℝ => unitVolumeStructureConstant P (M q.1) q.1 q.2 q.1 q.2) K :=
    (continuousOn_unitVolumeStructureConstant P X M hX hM _ (hK.image hιc) (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
      have hγQ : q.1 < Q q.1 := by rw [Q]; have : q.1 / 2 < 2 / q.1 := by rw [div_lt_div_iff₀ (by norm_num) hγ]; nlinarith
                                    linarith
      refine ⟨hγ, hγ2, hα2, hγQ, hα2, ?_⟩
      rw [show -sExp q.1 q.2 q.1 q.2 = (2 * Q q.1 - 2 * q.2 - q.1) / q.1 by unfold sExp; ring]
      refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
      · rw [div_lt_div_iff₀ hγ (by positivity), Q]; field_simp; nlinarith
      · rw [div_lt_iff₀ hγ, show 2 / q.1 * (Q q.1 - q.2) * q.1 = 2 * (Q q.1 - q.2) by field_simp]; linarith
      · rw [div_lt_iff₀ hγ, show 2 / q.1 * (Q q.1 - q.1) * q.1 = 2 * (Q q.1 - q.1) by field_simp]; linarith
      · rw [div_lt_iff₀ hγ, show 2 / q.1 * (Q q.1 - q.2) * q.1 = 2 * (Q q.1 - q.2) by field_simp]; linarith)).comp
      hιc.continuousOn (mapsTo_image _ K)
  have hlComp {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hf : ContinuousAt f q) {r : ℝ} (hr : f q = r)
      (hr1 : (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1)) : ContinuousAt (fun p => lFun (f p)) q ∧ lFun (f q) ≠ 0 := by
    have h1 : ∀ m : ℕ, f q ≠ -m := hr ▸ ofReal_ne_neg_nat_of_mem (by tauto)
    have h2 : ∀ m : ℕ, 1 - f q ≠ -m := by
      rw [hr, show (1 : ℂ) - r = ((1 - r : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_ne_neg_nat_of_mem (by rcases hr1 with ⟨_, _⟩ | ⟨_, _⟩ <;> [exact Or.inr (Or.inr ⟨by linarith, by linarith⟩); exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)])
    exact ⟨(continuousAt_lFun h1 h2).comp hf, lFun_ne_zero h1 h2⟩
  have hcoefCont : ContinuousOn (fun q : ℝ × ℝ => rbarCoefficient q.1 (q.2 : ℂ)) K := fun q hq => by
    apply ContinuousAt.continuousWithinAt
    obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
    have hQ : q.1 / 2 * Q q.1 = 1 + q.1 ^ 2 / 4 := by rw [Q]; field_simp; ring
    have hγsq : q.1 ^ 2 < 4 := by nlinarith
    have h1 := mul_lt_mul_of_pos_left hα1 (by positivity : 0 < q.1 / 2)
    have h2 := mul_lt_mul_of_pos_left hα2 (by positivity : 0 < q.1 / 2)
    have hc1 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
    have hc2 : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
    have cA := hlComp (f := fun p : ℝ × ℝ => (p.1 : ℂ) / 2 * p.2 - (p.1 : ℂ) ^ 2 / 4 - 1)
      (by fun_prop : Continuous _).continuousAt (r := q.1 / 2 * q.2 - q.1 ^ 2 / 4 - 1) (by push_cast; ring) (Or.inl ⟨by linarith, by linarith⟩)
    have cB := hlComp (f := fun p : ℝ × ℝ => 1 + (p.1 : ℂ) / 2 * ((p.2 : ℂ) - (Q p.1 : ℂ)))
      (continuousAt_const.add ((hc1.continuousAt.div_const _).mul (hc2.continuousAt.sub
        (Complex.continuous_ofReal.continuousAt.comp (by unfold Q; exact (continuousAt_const.div continuous_fst.continuousAt hγ.ne').add (continuous_fst.continuousAt.div_const _))))))
      (r := 1 + q.1 / 2 * (q.2 - Q q.1)) (by push_cast; ring) (Or.inr ⟨by linarith, by linarith⟩)
    have cC := hlComp (f := fun p : ℝ × ℝ => -((p.1 : ℂ) ^ 2) / 4) (by fun_prop : Continuous _).continuousAt
      (r := -(q.1 ^ 2) / 4) (by push_cast; ring) (Or.inl ⟨by linarith, by nlinarith [sq_pos_of_pos hγ]⟩)
    have cD := hlComp (f := fun p : ℝ × ℝ => (p.1 : ℂ) ^ 2 / 4) (by fun_prop : Continuous _).continuousAt
      (r := q.1 ^ 2 / 4) (by push_cast; ring) (Or.inr ⟨by positivity, by linarith⟩)
    have cpre : ContinuousAt (fun p : ℝ × ℝ => 2 * (Real.pi : ℂ) / (p.1 : ℂ)) q :=
      continuousAt_const.div hc1.continuousAt (Complex.ofReal_ne_zero.mpr hγ.ne')
    unfold rbarCoefficient
    exact (cpre.mul cA.1).div ((cB.1.mul cC.1).mul cD.1) (mul_ne_zero (mul_ne_zero cB.2 cC.2) cD.2)
  have hR : ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K :=
    (Complex.continuous_re.comp_continuousOn (hcoefCont.mul (Complex.continuous_ofReal.comp_continuousOn hCbar))).congr fun q hq => by
      obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
      obtain ⟨B', Z', -, hRD', _, -, -, f, -, hf, -, hcoef⟩ := hBarRRepresentation q.1 (M q.1) hγ hγ2 (hM q.1 hγ hγ2)
        {q.2} isCompact_singleton fun a ha => ha ▸ ⟨hα1, hα2⟩
      have hc := hcoef q.2 rfl; rw [hf q.2 rfl] at hc; rw [hc, Complex.ofReal_re]
      exact reflectionBarR_eq_of_isReflectionData P P q.1 q.2 (B q.1 q.2) (Z q.1) (B' q.2) Z' (hData q.1 hγ hγ2 q.2 hα1 hα2) (hRD' q.2 rfl)
  refine ⟨hR, fun hpole => ?_⟩
  have hγne : ∀ q ∈ K, q.1 ≠ 0 := fun q hq => (hKdom q hq).1.ne'
  have hp : ContinuousOn (fun q : ℝ × ℝ => reflectionExponent q.1 q.2) K := by
    unfold reflectionExponent Q
    exact (continuousOn_const.mul (((continuousOn_const.div continuous_fst.continuousOn hγne).add
      (continuous_fst.continuousOn.div_const _)).sub continuous_snd.continuousOn)).div continuous_fst.continuousOn hγne
  have hΓ : ContinuousOn (fun q : ℝ × ℝ => Real.Gamma (-reflectionExponent q.1 q.2)) K :=
    (show ContinuousOn Real.Gamma {x : ℝ | ∀ m : ℕ, x ≠ -m} from fun _ hx => (Real.differentiableAt_Gamma hx).continuousAt.continuousWithinAt).comp
      hp.neg fun q hq m hm => by
        obtain ⟨hγ, _, _, hα2⟩ := hKdom q hq
        have hp0 : 0 < reflectionExponent q.1 q.2 := div_pos (by linarith) hγ
        rcases m with _ | n
        · simp only [Nat.cast_zero, neg_zero] at hm; linarith
        · exact hpole q hq n (by linarith)
  exact (((continuousOn_const.rpow hp fun _ _ => Or.inl hμ.ne').mul hΓ).mul hp).mul hR

end DOZZ.Proofs

end
