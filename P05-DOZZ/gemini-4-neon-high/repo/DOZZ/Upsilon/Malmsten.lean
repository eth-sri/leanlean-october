/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Malmsten representation and Gamma identification -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace DOZZ.Proofs

noncomputable def malmstenRealIntegrand (x u : ℝ) : ℝ :=
  ((x - 1) * Real.exp (-u) +
    (Real.exp (-x * u) - Real.exp (-u)) / (1 - Real.exp (-u))) / u

private noncomputable def malmstenNum (x u : ℝ) : ℝ :=
  (x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) + Real.exp (-x * u) - Real.exp (-u)

private lemma malmsten_eq_num {x u : ℝ} (hu : 0 < u) :
    malmstenRealIntegrand x u = malmstenNum x u / (u * (1 - Real.exp (-u))) := by
  have hden : 1 - Real.exp (-u) ≠ 0 := (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).ne'
  rw [malmstenRealIntegrand, malmstenNum]; field_simp [hu.ne', hden]; ring

theorem malmstenRealIntegrand_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (malmstenRealIntegrand x) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (malmstenRealIntegrand x) volume :=
    (show Measurable (malmstenRealIntegrand x) by unfold malmstenRealIntegrand; fun_prop).aestronglyMeasurable
  have hc : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; exact ⟨fun h => by by_cases h1 : u ≤ 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr (lt_of_not_ge h1)], fun h => by rcases h with ⟨h, _⟩ | h <;> linarith⟩
  rw [hsplit, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcont : ContDiff ℝ 2 (malmstenNum x) := by unfold malmstenNum; fun_prop
    obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := malmstenNum x) (a := 0) (b := 1) (n := 1)
      (by norm_num) (hcont.contDiffOn.mono (subset_univ _))
    have ht0 : ∀ u, taylorWithinEval (malmstenNum x) 1 (Icc 0 1) 0 u = 0 := fun u => by
      have hd0 : deriv (malmstenNum x) 0 = 0 := by unfold malmstenNum; simp (disch := fun_prop); ring
      have hd1 : iteratedDerivWithin 1 (malmstenNum x) (Icc 0 1) 0 = 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hcont.contDiffAt.of_le (by norm_num)) (by simp)]
        simpa [iteratedDeriv_succ] using hd0
      simp [taylor_within_apply, malmstenNum, hd1]
    have hT : ∀ u ∈ Icc (0 : ℝ) 1, |malmstenNum x u| ≤ C * u ^ 2 := fun u hu => by
      have h := hC u hu; rw [ht0 u] at h; simpa using h
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (by simpa using hT 1 (by norm_num))
    refine Measure.integrableOn_of_bounded (s := Ioc 0 1) (by simp) hmeas (M := C / (1 - Real.exp (-1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hu0, hu1⟩
    have hden : 0 < u * (1 - Real.exp (-u)) := mul_pos hu0 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ)) (by linarith : 0 ≤ 1 - u) hu0.le (by ring)
    have hlin : (1 - Real.exp (-1)) * u ≤ 1 - Real.exp (-u) := by simp [smul_eq_mul] at hconv; linarith
    rw [Real.norm_eq_abs, malmsten_eq_num hu0, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    calc |malmstenNum x u| ≤ C * u ^ 2 := hT u ⟨hu0.le, hu1⟩
      _ = (C / (1 - Real.exp (-1))) * (u * ((1 - Real.exp (-1)) * u)) := by field_simp [hc.ne']
      _ ≤ (C / (1 - Real.exp (-1))) * (u * (1 - Real.exp (-u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin hu0.le) (by positivity)
  · let A : ℝ := (|x - 1| + 1) / (1 - Real.exp (-1))
    let B : ℝ := 1 / (1 - Real.exp (-1))
    have hmaj : IntegrableOn (fun u : ℝ => A * Real.exp (-u) + B * Real.exp (-x * u)) (Ioi 1) :=
      Integrable.add
        (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (b := 1) one_pos).const_mul A)
        (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 1 (b := x) hx).const_mul B)
    refine hmaj.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := le_of_lt hu
    have hu0 : 0 < u := by linarith
    have hfac : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    have hden : 0 < u * (1 - Real.exp (-u)) := mul_pos hu0 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
    have hdl : 1 - Real.exp (-1) ≤ u * (1 - Real.exp (-u)) :=
      (by linarith [Real.exp_le_exp.2 (show -u ≤ -1 by linarith)] : 1 - Real.exp (-1) ≤ 1 - Real.exp (-u)).trans
        (le_mul_of_one_le_left hfac hu1)
    have hnum : |malmstenNum x u| ≤ (|x - 1| + 1) * Real.exp (-u) + Real.exp (-x * u) := by
      unfold malmstenNum
      have h1 : |(x - 1) * Real.exp (-u) * (1 - Real.exp (-u))| ≤ |x - 1| * Real.exp (-u) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hfac]
        exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-u)])
      have h2 : |Real.exp (-x * u) - Real.exp (-u)| ≤ Real.exp (-x * u) + Real.exp (-u) := by
        simpa [abs_of_pos (Real.exp_pos _)] using abs_sub_le (Real.exp (-x * u)) 0 (Real.exp (-u))
      have := (abs_add_le ((x - 1) * Real.exp (-u) * (1 - Real.exp (-u))) (Real.exp (-x * u) - Real.exp (-u)))
      rw [show (x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) + (Real.exp (-x * u) - Real.exp (-u)) =
        (x - 1) * Real.exp (-u) * (1 - Real.exp (-u)) + Real.exp (-x * u) - Real.exp (-u) by ring] at this
      linarith
    rw [Real.norm_eq_abs, malmsten_eq_num hu0, abs_div, abs_of_pos hden]
    calc |malmstenNum x u| / (u * (1 - Real.exp (-u)))
        ≤ ((|x - 1| + 1) * Real.exp (-u) + Real.exp (-x * u)) / (1 - Real.exp (-1)) :=
          div_le_div₀ (by positivity) hnum hc hdl
      _ = A * Real.exp (-u) + B * Real.exp (-x * u) := by dsimp [A, B]; ring

noncomputable def malmstenRealH (x : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), malmstenRealIntegrand x u

theorem malmstenRealIntegrand_add_one_sub {x u : ℝ} (hu : 0 < u) :
    malmstenRealIntegrand (x + 1) u - malmstenRealIntegrand x u =
      u⁻¹ * (Real.exp (-u) - Real.exp (-x * u)) := by
  rw [malmsten_eq_num hu, malmsten_eq_num hu]; unfold malmstenNum
  have hden : 1 - Real.exp (-u) ≠ 0 := (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).ne'
  rw [show -(x + 1) * u = -u + -(x * u) by ring, Real.exp_add]
  field_simp [hden, hu.ne']; ring

theorem malmstenRealH_exp_eq_Gamma {x : ℝ} (hx : 0 < x) :
    Real.exp (malmstenRealH x) = Real.Gamma x := by
  have hconv : ConvexOn ℝ (Ioi 0) (Real.log ∘ fun y => Real.exp (malmstenRealH y)) := by
    have hEq : (Real.log ∘ fun y => Real.exp (malmstenRealH y)) = malmstenRealH := funext fun y => Real.log_exp _
    rw [hEq]; refine ⟨convex_Ioi _, fun y hy z hz a b ha hb hab => ?_⟩
    have hy0 : 0 < y := hy
    have hz0 : 0 < z := hz
    have hyz : 0 < a * y + b * z := by rcases le_total y z with h | h <;> nlinarith
    have hiy := malmstenRealIntegrand_integrableOn hy0
    have hiz := malmstenRealIntegrand_integrableOn hz0
    have hle := integral_mono_ae (μ := volume.restrict (Ioi 0))
      (malmstenRealIntegrand_integrableOn hyz)
      (show Integrable (fun u => a * malmstenRealIntegrand y u + b * malmstenRealIntegrand z u) (volume.restrict (Ioi 0)) from
        (hiy.const_mul a).add (hiz.const_mul b)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        have hden : 0 < u * (1 - Real.exp (-u)) := mul_pos hu0 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
        have hexp : Real.exp (-(a * y + b * z) * u) ≤ a * Real.exp (-y * u) + b * Real.exp (-z * u) := by
          convert convexOn_exp.2 (mem_univ (-y * u)) (mem_univ (-z * u)) ha hb hab using 1; ring_nf
        have hnum : malmstenNum (a * y + b * z) u ≤ a * malmstenNum y u + b * malmstenNum z u := by
          unfold malmstenNum
          have hlin : (a * y + b * z - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u) =
              a * ((y - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) +
              b * ((z - 1) * Real.exp (-u) * (1 - Real.exp (-u)) - Real.exp (-u)) := by
            linear_combination (Real.exp (-u) * (1 - Real.exp (-u)) + Real.exp (-u)) * hab
          linarith
        rw [malmsten_eq_num hu0, malmsten_eq_num hu0, malmsten_eq_num hu0]
        calc malmstenNum (a * y + b * z) u / (u * (1 - Real.exp (-u)))
            ≤ (a * malmstenNum y u + b * malmstenNum z u) / (u * (1 - Real.exp (-u))) := div_le_div_of_nonneg_right hnum hden.le
          _ = _ := by ring)
    rw [integral_add (hiy.const_mul a) (hiz.const_mul b), integral_const_mul, integral_const_mul] at hle
    simpa [malmstenRealH, smul_eq_mul] using hle
  have hfeq : ∀ {y : ℝ}, 0 < y → Real.exp (malmstenRealH (y + 1)) = y * Real.exp (malmstenRealH y) := fun {y} hy => by
    have h1 := malmstenRealIntegrand_integrableOn (add_pos hy one_pos)
    have h0 := malmstenRealIntegrand_integrableOn hy
    have hhint : IntegrableOn (fun u : ℝ => u⁻¹ • (Real.exp (-(1 * u)) - Real.exp (-(y * u)))) (Ioi 0) := by
      refine (h1.sub h0).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa [smul_eq_mul, one_mul] using malmstenRealIntegrand_add_one_sub hu
    have hfr := Frullani.integral_Ioi_eq
      ((show Continuous (fun u : ℝ => Real.exp (-u)) by fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      one_pos hy
      (by simpa using (show ContinuousAt (fun u : ℝ => Real.exp (-u)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds)
      Real.tendsto_exp_neg_atTop_nhds_zero hhint
    have hdiff : malmstenRealH (y + 1) - malmstenRealH y = Real.log y := by
      rw [malmstenRealH, malmstenRealH, ← integral_sub h1 h0,
        setIntegral_congr_fun measurableSet_Ioi fun u hu => malmstenRealIntegrand_add_one_sub hu]
      simpa [smul_eq_mul, one_mul] using hfr
    rw [show malmstenRealH (y + 1) = malmstenRealH y + Real.log y by linarith, Real.exp_add, Real.exp_log hy]; ring
  exact Real.eq_Gamma_of_log_convex hconv hfeq (fun _ => Real.exp_pos _)
    (by simp [malmstenRealH, malmstenRealIntegrand]) hx

end DOZZ.Proofs
